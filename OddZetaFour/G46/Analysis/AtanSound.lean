import OddZetaFour.G46.Analysis.AtanSeriesSound

/-! Range reduction for the reference arctangent, including its integer
arguments and the monotone endpoint enclosure. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open private atanUnit atanNonneg one from OddZetaFour.G46.Certificate.Analytic.Bounds

private theorem ratio_narrow (a d : ℤ) (hd : 0 < d) :
    (Bounds.ofRatio a d).hi ≤ (Bounds.ofRatio a d).lo+1 := by
  unfold Bounds.ofRatio ceilDiv
  dsimp
  rw [neg_le]
  apply (Int.le_ediv_iff_mul_le hd).2
  rw [neg_mul,le_neg]
  simpa only [neg_neg] using (Int.lt_ediv_add_one_mul_self (a*unit) hd).le

private theorem atanUnit_encloses {p a : Bounds} {x : ℝ}
    (hp : Encloses p Real.pi) (ha : Encloses a x)
    (hlo : 0 ≤ a.lo) (hhi : a.hi ≤ unit) (hwidth : a.hi ≤ a.lo+1) :
    Encloses (atanUnit p a) (Real.arctan x) := by
  have hloR : 0 ≤ (a.lo:ℝ) := by exact_mod_cast hlo
  have hhiR : (a.hi:ℝ) ≤ unit := by exact_mod_cast hhi
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (hloR.trans ha.1) unit_pos
  have hx' : x ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_left unit_pos).1
    simpa using ha.2.trans hhiR
  unfold atanUnit
  split_ifs with hm
  · have hpos : 0 < (a+Bounds.ofInt 1).lo := by
      change 0 < a.lo+1*unit
      linarith only [hlo,unit_pos_int]
    have harg := (ha.sub (encloses_ofInt 1)).divPositive (ha.add (encloses_ofInt 1)) hpos
    push_cast at harg
    have hd : 0 < x+1 := by positivity
    have hhalf : (1/2:ℝ) ≤ x := by
      have heq : (↑(unit/2:ℤ):ℝ) = (unit:ℝ)/2 := by norm_num [unit]
      have h := (show (↑(unit/2:ℤ):ℝ) ≤ (a.lo:ℝ) by exact_mod_cast hm.le).trans ha.1
      rw [heq,div_eq_mul_inv] at h
      exact (mul_le_mul_iff_of_pos_left unit_pos).1 (by simpa only [one_div] using h)
    have hh : |(x-1)/(x+1)| ≤ 11/20 := by
      apply abs_le.2
      constructor
      · apply (le_div_iff₀ hd).2
        linarith only [hhalf]
      · exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') hd.le).trans (by norm_num)
    have hs := (hp.divInt (show (0:ℤ)<4 by decide)).add (atanSmall_encloses harg hh)
    push_cast at hs
    have h_arctan := Real.arctan_add (x:=1) (y:=(x-1)/(x+1)) (by
      rw [one_mul,div_lt_one hd]
      linarith)
    have he : ((1:ℝ)+(x-1)/(x+1))/(1-1*((x-1)/(x+1))) = x := by
      field_simp [hd.ne'] <;> ring
    rw [Real.arctan_one,he] at h_arctan
    rw [←h_arctan]
    exact hs
  · have hInt : a.hi ≤ unit/2+1 := hwidth.trans (Int.add_le_add_right (le_of_not_gt hm) _)
    have hR : (a.hi:ℝ) ≤ (unit:ℝ)*(11/20) := by
      apply (Int.cast_le (R:=ℝ)).2 hInt |>.trans _
      norm_num [unit]
    have hb := (mul_le_mul_iff_of_pos_left unit_pos).1 (ha.2.trans hR)
    exact atanSmall_encloses ha (by rwa [abs_of_nonneg hx])

private theorem atanNonneg_encloses {p : Bounds} (hp : Encloses p Real.pi) {q : ℤ} (hq : 0 ≤ q) :
    Encloses (atanNonneg p q) (Real.arctan ((q:ℝ)/unit)) := by
  unfold atanNonneg
  split_ifs with h
  · have hq' : 0 < q := unit_pos_int.trans h
    have h₁ : 0 ≤ (Bounds.ofRatio unit q).lo := by
      exact Int.ediv_nonneg (mul_nonneg unit_pos_int.le unit_pos_int.le) hq'.le
    have h₂ : (Bounds.ofRatio unit q).hi ≤ unit := by
      unfold Bounds.ofRatio ceilDiv
      dsimp
      rw [neg_le]
      apply (Int.le_ediv_iff_mul_le hq').2
      nlinarith only [h,unit_pos_int]
    have H := (hp.divInt (show (0:ℤ)<2 by decide)).sub
      (atanUnit_encloses hp (encloses_ofRatio unit q hq') h₁ h₂ (ratio_narrow unit q hq'))
    have hqR : (0:ℝ)<q := by exact_mod_cast hq'
    have h_inv : ((unit:ℝ)/q) = ((q:ℝ)/unit)⁻¹ := by rw [inv_div]
    rw [h_inv, Real.arctan_inv_of_pos (div_pos hqR unit_pos)] at H
    convert H using 1
    push_cast
    ring
  · exact atanUnit_encloses hp (encloses_point q) hq (le_of_not_gt h) (by simp [Bounds.point])

theorem atanPoint_encloses {p : Bounds} (hp : Encloses p Real.pi) (q : ℤ) :
    Encloses (Bounds.atanPoint p q) (Real.arctan ((q:ℝ)/unit)) := by
  unfold Bounds.atanPoint
  split_ifs with h
  · have H := (atanNonneg_encloses hp (q := -q) (by omega)).neg
    simpa only [Int.cast_neg,neg_div,Real.arctan_neg,neg_neg] using H
  · exact atanNonneg_encloses hp (le_of_not_gt h)

theorem Encloses.atan {a p : Bounds} {x : ℝ} (ha : Encloses a x) (hp : Encloses p Real.pi) :
    Encloses (a.atan p) (Real.arctan x) := by
  have hl : (a.lo:ℝ)/unit ≤ x := (div_le_iff₀ unit_pos).2 (by linarith only [ha.1])
  have hu : x ≤ (a.hi:ℝ)/unit := (le_div_iff₀ unit_pos).2 (by linarith only [ha.2])
  have L := (atanPoint_encloses hp a.lo).1.trans
    (mul_le_mul_of_nonneg_left (Real.arctan_le_arctan_iff.mpr hl) unit_pos.le)
  have U := (mul_le_mul_of_nonneg_left (Real.arctan_le_arctan_iff.mpr hu) unit_pos.le).trans
    (atanPoint_encloses hp a.hi).2
  unfold Bounds.atan
  split_ifs with h
  · rw [←h] at U
    exact ⟨L,U⟩
  · exact ⟨L,U⟩

end OddZetaFour.G46.Analysis
