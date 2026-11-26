import OddZetaFour.G46.Analysis.BernsteinSound
import OddZetaFour.G46.Analysis.ClippedCurvature
import OddZetaFour.G46.Analysis.PanelChord

/-! Soundness of the two integer estimates for the clipped-circle Hessian. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic Set
open private quarticRange12 derivativeAbs12 secondLower12 logNumerLower60
  circleShift quarticSumSq circleCurvature from OddZetaFour.G46.Certificate.Analytic.FastGeometry

private theorem floor_real (a b : ℤ) (hb : 0 < b) :
    ((a/b : ℤ) : ℝ) ≤ (a : ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem cast_sign_choice (z a b : ℤ) :
    (((if z<0 then a else b):ℤ):ℝ) =
      if (z:ℝ)<0 then (a:ℝ) else (b:ℝ) := by
  by_cases h : z<0
  · have hz : (z:ℝ)<0 := by exact_mod_cast h
    simp [h,hz]
  · have hz : ¬ (z:ℝ)<0 := by exact_mod_cast h
    simp [h,hz]
private theorem bound_ratio {num low den high value : ℝ}
    (hlow : 0 < low) (hl : low ≤ den) (hu : den ≤ high) (hn : num ≤ value) :
    num/(if num < 0 then low else high) ≤ value/den := by
  have hp := hlow.trans_le hl
  split_ifs with h
  · apply le_trans _ (div_le_div_of_nonneg_right hn hp.le)
    apply (div_le_div_iff₀ hlow hp).mpr
    nlinarith only [mul_nonneg (neg_nonneg.mpr h.le) (sub_nonneg.mpr hl)]
  · exact (div_le_div_of_nonneg_left (le_of_not_gt h) hp hu).trans
      (div_le_div_of_nonneg_right hn hp.le)

private theorem square_ratio_bound {d D n N : ℝ}
    (hD : 0<D) (hd : D≤d) (hN : |n|≤N) :
    (n/d)^2 ≤ (N/D)^2 := by
  have hp := hD.trans_le hd
  have hN0 := (abs_nonneg n).trans hN
  have hh : |n/d| ≤ N/D := by
    rw [abs_div,abs_of_pos hp]
    exact (div_le_div_of_nonneg_right hN hp.le).trans
      (div_le_div_of_nonneg_left hN0 hD hd)
  simpa using pow_le_pow_left₀ (abs_nonneg (n/d)) hh 2

private theorem normalized_floor {n d : ℤ} (hd : 0<d) :
    (((unit*n/d : ℤ) : ℝ)/(unit:ℝ)) ≤ (n:ℝ)/d := by
  have hU : 0<(unit:ℝ) := by norm_num [unit]
  have hD : 0<(d:ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ((unit:ℝ)*(n:ℝ)/(d:ℝ))/(unit:ℝ) :=
      div_le_div_of_nonneg_right (by simpa only [Int.cast_mul] using floor_real (unit*n) d hd) hU.le
    _ = _ := by field_simp [hU.ne',hD.ne']

private theorem normalized_ceil {n d : ℤ} (hd : 0<d) :
    (n:ℝ)/d ≤ (ceilDiv (unit*n) d:ℝ)/(unit:ℝ) := by
  have hU : 0<(unit:ℝ) := by norm_num [unit]
  have hD : 0<(d:ℝ) := by exact_mod_cast hd
  calc
    _ = ((unit:ℝ)*(n:ℝ)/(d:ℝ))/(unit:ℝ) := by field_simp [hU.ne',hD.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (by simpa only [Int.cast_mul] using chord_ceil_upper_real (unit*n) d hd) hU.le

private def circleQuartic (a b : Quadratic) (c : FastCircle) : Quartic :=
  quarticSumSq {a with a := a.a-c.x*circleShift}
    {b with a := b.a-c.y*circleShift}

private theorem circleCurvature_majorizes (g : Quartic) (r : ℤ) (hr : 0<r)
    {t : ℝ} (ht : t∈Icc 0 1) (hclip : (r:ℝ)/12<quarticValue g t) :
    let lower := (quarticRange12 g).1
    let upper := (quarticRange12 g).2
    let den := max lower r
    let dd := secondLower12 g
    let dp := derivativeAbs12 g
    let first := unit*dd/(if dd < 0 then den else upper) - ceilDiv (unit*dp^2) (den*den)
    let both := if first < 0 ∧ lower ≤ 3*r then
        let numer := logNumerLower60 g
        let s := if numer < 0 then den else upper
        max first (unit*numer*144/(60*s*s))
      else first
    (both:ℝ)/(unit:ℝ) ≤ quarticSecond g t/quarticValue g t
      -(quarticSlope g t/quarticValue g t)^2 := by
  dsimp only
  let lo := (quarticRange12 g).1
  let hi := (quarticRange12 g).2
  let den := max lo r
  let dd := secondLower12 g
  let dp := derivativeAbs12 g
  let first := unit*dd/(if dd<0 then den else hi) - ceilDiv (unit*dp^2) (den*den)
  let n := logNumerLower60 g
  let s := if n<0 then den else hi
  change (((if first<0 ∧ lo≤3*r then max first (unit*n*144/(60*s*s)) else first) : ℤ) : ℝ) /
    (unit:ℝ) ≤ _
  have hR : (r:ℝ) < 12*quarticValue g t := by linarith
  have hpos : 0<den := hr.trans_le (le_max_right _ _)
  have hP : 0<(den:ℝ) := by exact_mod_cast hpos
  have hD : (den:ℝ)≤12*quarticValue g t := by
    rw [Int.cast_max]
    exact max_le (quartic_range12_sound g ht).1 hR.le
  have hU := (quartic_range12_sound g ht).2
  have hhi : 0<hi := by exact_mod_cast hP.trans_le (hD.trans hU)
  have b1 := normalized_floor (n:=dd) (d:=if dd<0 then den else hi) (by split_ifs <;> assumption)
  have b2 := normalized_ceil (n:=dp^2) (d:=den*den) (by positivity)
  have q1 := bound_ratio hP hD hU (quartic_second12_sound g ht)
  push_cast at b2
  have b1' : ((unit*dd/(if dd<0 then den else hi) : ℤ):ℝ)/(unit:ℝ) ≤
      (12*quarticSecond g t)/(12*quarticValue g t) := by
    refine b1.trans ?_
    simpa only [cast_sign_choice] using q1
  have q2 := square_ratio_bound hP hD (quartic_slope12_sound g ht)
  have first_le : (first:ℝ)/(unit:ℝ) ≤ quarticSecond g t/quarticValue g t
      -(quarticSlope g t/quarticValue g t)^2 := by
    have hq : 0<quarticValue g t := by linarith
    rw [show (12*quarticSecond g t)/(12*quarticValue g t) =
      quarticSecond g t/quarticValue g t by field_simp] at b1'
    rw [show (12*quarticSlope g t/(12*quarticValue g t))^2 =
      (quarticSlope g t/quarticValue g t)^2 by field_simp] at q2
    have e : ((dp:ℝ)/(den:ℝ))^2 = (dp:ℝ)^2/((den:ℝ)*(den:ℝ)) := by ring
    rw [e] at q2
    unfold first
    push_cast
    rw [sub_div]
    exact sub_le_sub b1' (q2.trans b2)
  split_ifs with h
  · rw [Int.cast_max, ←max_div_div_right (by norm_num [unit] : 0≤(unit:ℝ)),max_le_iff]
    refine ⟨first_le,?_⟩
    have hs : 0<s := by unfold s; split_ifs <;> assumption
    have hq : 0<quarticValue g t := by linarith
    have b := normalized_floor (n:=n*144) (d:=60*s*s) (by positivity)
    rw [←mul_assoc] at b
    push_cast at b
    refine b.trans ?_
    have nr := quartic_log_numer60_sound g ht
    have h60 : 0<(60:ℝ)*(den:ℝ)^2 := by positivity
    have hs' : (s:ℝ) = if (n:ℝ)<0 then (den:ℝ) else hi := by
      exact cast_sign_choice n den hi
    rw [hs']
    have H := bound_ratio (num:=(n:ℝ)*144) (low:=60*(den:ℝ)^2)
      (den:=60*(12*quarticValue g t)^2) (high:=60*(hi:ℝ)^2)
      h60
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP.le hD 2) (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hU 2) (by norm_num))
      (mul_le_mul_of_nonneg_right nr (by norm_num : (0:ℝ)≤144))
    have E : 144*(n:ℝ)<0 ↔ (n:ℝ)<0 := by constructor <;> intro h <;> linarith
    rw [mul_comm (n:ℝ),if_congr E rfl rfl] at H
    calc
      _ = 144*(n:ℝ)/(if (n:ℝ)<0 then 60*(den:ℝ)^2 else 60*(hi:ℝ)^2) := by
        split_ifs <;> congr 1 <;> ring
      _ ≤ 60*(quarticSecond g t*quarticValue g t-quarticSlope g t^2)*144 /
          (60*(12*quarticValue g t)^2) := H
      _ = _ := by field_simp [hq.ne'] <;> ring
  · exact first_le

theorem circleCurvature_convex (a b : Quadratic) (c : FastCircle) (hr : 0<c.radius) :
    let g := circleQuartic a b c
    let r : ℤ := 12*(c.radius*circleShift)^2
    ConvexOn ℝ (Icc 0 1) (fun t =>
      Real.log (max ((r:ℝ)/12) (quarticValue g t))
        -(circleCurvature a b c:ℝ)/(unit:ℝ)*t^2/2) := by
  dsimp only
  let g := circleQuartic a b c
  let r : ℤ := 12*(c.radius*circleShift)^2
  let lo := (quarticRange12 g).1
  let hi := (quarticRange12 g).2
  let den := max lo r
  let dd := secondLower12 g
  let dp := derivativeAbs12 g
  let first := unit*dd/(if dd<0 then den else hi)-ceilDiv (unit*dp^2) (den*den)
  let both := if first<0 ∧ lo≤3*r then
      let n := logNumerLower60 g
      let s := if n<0 then den else hi
      max first (unit*n*144/(60*s*s))
    else first
  have hr' : 0<r := by
    unfold r
    have hS : 0<circleShift := by decide +kernel
    positivity
  have hrR : 0<(r:ℝ)/12 := div_pos (by exact_mod_cast hr') (by norm_num)
  change ConvexOn ℝ (Icc 0 1) (fun t =>
    Real.log (max ((r:ℝ)/12) (quarticValue g t)) -
      (((if hi≤r then 0 else if lo≤r then min 0 both else both):ℤ):ℝ)/(unit:ℝ)*t^2/2)
  by_cases hh : hi≤r
  · simp only [ite_eq_left hh,Int.cast_zero,zero_div,zero_mul,sub_zero]
    apply (convexOn_const (c:=Real.log ((r:ℝ)/12)) (convex_Icc _ _)).congr
    intro t ht
    have hhR : (hi:ℝ)≤r := by exact_mod_cast hh
    have hg := (quartic_range12_sound g ht).2.trans hhR
    change Real.log ((r:ℝ)/12) = Real.log (max ((r:ℝ)/12) (quarticValue g t))
    have hm : quarticValue g t ≤ (r:ℝ)/12 := by linarith only [hg]
    rw [max_eq_left hm]
  · simp only [ite_eq_right hh]
    apply clipped_log_convex hrR (by unfold quarticValue; fun_prop)
      (quarticValue_deriv g) (quarticSlope_deriv g)
    · intro t ht hclip
      have H := circleCurvature_majorizes g r hr' ⟨ht.1.le,ht.2.le⟩ hclip
      split_ifs with h
      · refine le_trans ?_ H
        have u : (0:ℝ)<unit := by norm_num [unit]
        exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_right (0:ℤ) both) u.le
      · exact H
    · by_cases hl : lo≤r
      · left
        rw [ite_eq_left hl]
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast min_le_left (0:ℤ) both)
          (by norm_num [unit])
      · right
        intro t ht
        have H := (quartic_range12_sound g ⟨ht.1.le,ht.2.le⟩).1
        have hlR : (r:ℝ)<lo := by exact_mod_cast lt_of_not_ge hl
        linarith

end OddZetaFour.G46.Analysis
