import OddZetaFour.G46.Analysis.PhaseEndpoints
import OddZetaFour.G46.Analysis.PanelCoverage
import OddZetaSix.B40a.Analysis.Curvature
import OddZetaSix.B40a.Analysis.PhaseCurvature
import Batteries.Tactic.OpenPrivate

/-! The fixed-point phase Hessian uses the exact lower and upper squared
distance of an affine segment from the origin. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OddZetaFour.G46.Analysis

open Set Certificate.Analytic
open OddZetaSix.B40a.Cert (primReal lineX lineQ linePrim lineD lineDD
  linePrim_deriv lineD_deriv linePrim_cont_at)
open private phaseEnds phaseCurvature from OddZetaFour.G46.Certificate.Analytic.FastGeometry

private def pointDelta (p q : IntPoint) : IntPoint := ⟨q.x-p.x,q.y-p.y⟩
private def spanX (p q : IntPoint) (t : ℝ) : ℝ := (p.x:ℝ)+((q.x:ℝ)-p.x)*t
private def spanY (p q : IntPoint) (t : ℝ) : ℝ := (p.y:ℝ)+((q.y:ℝ)-p.y)*t
private def pointAbsSq (p : IntPoint) : ℤ := p.x*p.x+p.y*p.y
private def pointDot (p v : IntPoint) : ℤ := -(p.x*v.x+p.y*v.y)
private def pointCross (p v : IntPoint) : ℤ := p.x*v.y-p.y*v.x
private def minDistSq (p q : IntPoint) : ℤ :=
  let v := pointDelta p q
  let speed := pointAbsSq v
  let dot := pointDot p v
  let cross := pointCross p v
  if dot ≤ 0 then pointAbsSq p else if speed ≤ dot then pointAbsSq q else cross*cross/speed

private theorem minDistSq_sound (p q : IntPoint) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (minDistSq p q:ℝ) ≤ spanX p q t^2+spanY p q t^2 ∧
      spanX p q t^2+spanY p q t^2 ≤ (max (pointAbsSq p) (pointAbsSq q):ℝ) := by
  let v := pointDelta p q
  let D := spanX p q t^2+spanY p q t^2
  let d0 := (pointAbsSq p:ℝ)
  let d1 := (pointAbsSq q:ℝ)
  let speed := (pointAbsSq v:ℝ)
  let dot := (pointDot p v:ℝ)
  let cross := (pointCross p v:ℝ)
  have hSpeed : 0≤speed := by
    unfold speed pointAbsSq
    push_cast
    nlinarith only [sq_nonneg (v.x:ℝ),sq_nonneg (v.y:ℝ)]
  have e₀ : D-d0=t*(speed*t-2*dot) := by
    unfold D d0 speed dot v spanX spanY pointDelta pointAbsSq pointDot
    push_cast
    ring
  have e₁ : D-d1=(1-t)*(2*dot-speed*(t+1)) := by
    unfold D d1 speed dot v spanX spanY pointDelta pointAbsSq pointDot
    push_cast
    ring
  have e₂ : speed*D-cross^2=(speed*t-dot)^2 := by
    unfold D speed dot cross v spanX spanY pointDelta pointAbsSq pointDot pointCross
    push_cast
    ring
  have e₃ : D=(1-t)*d0+t*d1-(1-t)*t*speed := by
    unfold D d0 d1 speed v spanX spanY pointDelta pointAbsSq
    push_cast
    ring
  constructor
  · change ((if pointDot p v≤0 then pointAbsSq p else
        if pointAbsSq v≤pointDot p v then pointAbsSq q
        else pointCross p v*pointCross p v/pointAbsSq v : ℤ):ℝ) ≤ D
    split_ifs with h₀ h₁
    · have hd : dot≤0 := by unfold dot; exact_mod_cast h₀
      have H := mul_nonneg ht.1 (show 0≤speed*t-2*dot by nlinarith only [mul_nonneg hSpeed ht.1,hd])
      linarith only [e₀,H]
    · have hd : speed≤dot := by unfold speed dot; exact_mod_cast h₁
      have H := mul_nonneg (sub_nonneg.mpr ht.2)
        (show 0≤2*dot-speed*(t+1) by nlinarith only [hd,mul_nonneg hSpeed (sub_nonneg.mpr ht.2)])
      linarith only [e₁,H]
    · have hs : 0<pointAbsSq v := (lt_of_not_ge h₀).trans (lt_of_not_ge h₁)
      have hsR : 0<speed := by unfold speed; exact_mod_cast hs
      have H := Int.ediv_mul_le (pointCross p v*pointCross p v) hs.ne'
      have HR : (((pointCross p v*pointCross p v/pointAbsSq v:ℤ):ℝ))*speed≤cross^2 := by
        unfold speed cross
        exact_mod_cast (by simpa [pow_two] using H :
          (pointCross p v*pointCross p v/pointAbsSq v)*pointAbsSq v≤(pointCross p v)^2)
      exact le_of_mul_le_mul_right (by
        nlinarith only [HR,e₂,sq_nonneg (speed*t-dot)]) hsR
  · change D≤max d0 d1
    rw [e₃]
    have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_left d0 d1) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (le_max_right d0 d1) ht.1)
    nlinarith only [h,mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) hSpeed]

private def phaseNumer (p q : IntPoint) (sign : ℤ) (t : ℝ) : ℝ :=
  let dx := (q.x:ℝ)-p.x
  let dy := (q.y:ℝ)-p.y
  (sign:ℝ)*((dx^2-dy^2)*spanX p q t+2*dx*dy*spanY p q t)

private theorem phaseNumer_lower (p q : IntPoint) (sign : ℤ) {t : ℝ} (ht : t∈Icc 0 1) :
    min (phaseNumer p q sign 0) (phaseNumer p q sign 1) ≤ phaseNumer p q sign t := by
  have e : phaseNumer p q sign t =
      (1-t)*phaseNumer p q sign 0 + t*phaseNumer p q sign 1 := by
    unfold phaseNumer spanX spanY
    ring
  rw [e]
  have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_left
    (phaseNumer p q sign 0) (phaseNumer p q sign 1)) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (min_le_right (phaseNumer p q sign 0)
      (phaseNumer p q sign 1)) ht.1)
  linarith only [h, show (1-t)*min (phaseNumer p q sign 0) (phaseNumer p q sign 1) +
    t*min (phaseNumer p q sign 0) (phaseNumer p q sign 1) =
      min (phaseNumer p q sign 0) (phaseNumer p q sign 1) by ring]

private theorem curveUnit_pos : 0<curveUnit := by decide +kernel
private theorem phaseCurvature_lower (p q : IntPoint) (sign low : ℤ)
    (hc : phaseCurvature p q (pointDelta p q) sign = some low)
    {t : ℝ} (ht : t∈Icc 0 1) :
    0<spanX p q t^2+spanY p q t^2 ∧
      (low:ℝ)/(unit:ℝ) ≤ phaseNumer p q sign t/((curveUnit:ℝ)*(spanX p q t^2+spanY p q t^2)) := by
  let v := pointDelta p q
  let d0 := pointAbsSq p
  let d1 := pointAbsSq q
  let lo := minDistSq p q
  let hi := max d0 d1
  let rr := v.x*v.x-v.y*v.y
  let ii := 2*v.x*v.y
  let nu := min (sign*(rr*p.x+ii*p.y)) (sign*(rr*q.x+ii*q.y))
  let den := if nu<0 then lo else hi
  change (if lo≤0 then none else some (unit*nu/(curveUnit*den)))=some low at hc
  have hlo : 0<lo := by
    by_contra! h
    simp [h] at hc
  simp only [if_neg (not_le_of_gt hlo),Option.some.injEq] at hc
  subst low
  let D := spanX p q t^2+spanY p q t^2
  have hl : (lo:ℝ)≤D := (minDistSq_sound p q ht).1
  have hU : D≤(hi:ℝ) := by simpa only [hi,d0,d1,Int.cast_max] using (minDistSq_sound p q ht).2
  have hlR : 0<(lo:ℝ) := by exact_mod_cast hlo
  have hp := hlR.trans_le hl
  have hhR : 0<(hi:ℝ) := hp.trans_le hU
  have hh : 0 < hi := by exact_mod_cast hhR
  have hd : 0<den := by unfold den; split_ifs <;> assumption
  have hd' : 0<curveUnit*den := mul_pos curveUnit_pos hd
  have hx : 0<(curveUnit:ℝ) := by exact_mod_cast curveUnit_pos
  have hu : 0<(unit:ℝ) := by norm_num [unit]
  have hFloor : ((unit*nu/(curveUnit*den):ℤ):ℝ)/(unit:ℝ) ≤ (nu:ℝ)/((curveUnit:ℝ)*(den:ℝ)) := by
    have hD : 0<(curveUnit:ℝ)*(den:ℝ) := by exact_mod_cast hd'
    have hQ : (((unit*nu/(curveUnit*den):ℤ):ℝ)) ≤
        ((unit:ℝ)*(nu:ℝ))/((curveUnit:ℝ)*(den:ℝ)) := by
      apply (le_div_iff₀ hD).mpr
      exact_mod_cast Int.ediv_mul_le (unit*nu) hd'.ne'
    refine (div_le_div_of_nonneg_right hQ hu.le).trans_eq ?_
    field_simp [hD.ne', hu.ne']
  have hNu : (nu:ℝ) ≤ phaseNumer p q sign t := by
    have e : (nu:ℝ)=min (phaseNumer p q sign 0) (phaseNumer p q sign 1) := by
      unfold nu rr ii phaseNumer spanX spanY v pointDelta
      push_cast
      congr 1 <;> ring
    rw [e]
    exact phaseNumer_lower p q sign ht
  refine ⟨hp,hFloor.trans ?_⟩
  have hDn := mul_pos hx hp
  apply le_trans _ (div_le_div_of_nonneg_right hNu hDn.le)
  unfold den
  split_ifs with hn <;> push_cast
  · apply (div_le_div_iff₀ (mul_pos hx hlR) hDn).mpr
    have hR : (nu:ℝ) ≤ 0 := by exact_mod_cast hn.le
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hl hx.le) hR
  · exact div_le_div_of_nonneg_left (by exact_mod_cast le_of_not_gt hn) hDn
      (mul_le_mul_of_nonneg_left hU hx.le)

private theorem signedPrim_convex (p q : IntPoint) (sign low : ℤ)
    (hy : 0≤p.y) (hyq : p.y<q.y) (hc : phaseCurvature p q (pointDelta p q) sign=some low) :
    ConvexOn ℝ (Icc 0 1) (fun t =>
      (sign:ℝ)*primReal (spanX p q t/curveUnit) (spanY p q t/curveUnit)
        - (low:ℝ)/(unit:ℝ)*t^2/2) := by
  let S := (curveUnit:ℝ)
  let A := (q.y:ℝ)-p.y
  let B := (q.x:ℝ)-p.x
  let m := B/A
  let c := (p.x:ℝ)/S-m*((p.y:ℝ)/S)
  let y := fun t => spanY p q t/S
  have hS : 0<S := by unfold S; exact_mod_cast curveUnit_pos
  have hA : 0<A := sub_pos.mpr (by exact_mod_cast hyq)
  have hY (t : ℝ) : HasDerivAt y (A/S) t := by
    unfold y spanY A
    simpa only [Pi.add_def,Pi.mul_def,id_eq,mul_one,zero_add] using
      (((hasDerivAt_const t (p.y:ℝ)).add
      ((hasDerivAt_id t).const_mul ((q.y:ℝ)-p.y))).div_const S)
  have hYZ (t : ℝ) : lineX m c (y t)=spanX p q t/S := by
    have hm : m*A=B := div_mul_cancel₀ _ hA.ne'
    change m*(((p.y:ℝ)+A*t)/S)+((p.x:ℝ)/S-m*((p.y:ℝ)/S)) =
      ((p.x:ℝ)+B*t)/S
    calc
      _ = ((p.x:ℝ)+(m*A)*t)/S := by ring
      _ = _ := by rw [hm]
  have hQ (t : ℝ) : lineQ m c (y t)=(spanX p q t^2+spanY p q t^2)/S^2 := by
    rw [lineQ,hYZ]
    unfold y
    ring
  let f : ℝ → ℝ := fun t => (sign:ℝ)*linePrim m c (y t)
  let f' : ℝ → ℝ := fun t => (sign:ℝ)*(lineD m c (y t)*(A/S))
  have hcont : ContinuousOn f (Icc 0 1) := by
    intro t ht
    have hQpos : 0<lineQ m c (y t) := by
      rw [hQ]
      exact div_pos (phaseCurvature_lower p q sign low hc ht).1 (by positivity)
    exact (((linePrim_cont_at m c (y t) hQpos).comp (hY t).continuousAt).const_mul _).continuousWithinAt
  have hyp (t : ℝ) (ht : t∈Ioo 0 1) : 0<y t := by
    unfold y spanY
    exact div_pos (add_pos_of_nonneg_of_pos (by exact_mod_cast hy) (mul_pos hA ht.1)) hS
  have hder (t : ℝ) (ht : t∈Ioo 0 1) : HasDerivAt f (f' t) t := by
    exact ((linePrim_deriv m c (y t) (hyp t ht).ne').comp t (hY t)).const_mul _
  have hder₂ (t : ℝ) (ht : t∈Ioo 0 1) :
      HasDerivAt f' (phaseNumer p q sign t/(S*(spanX p q t^2+spanY p q t^2))) t := by
    apply ((((lineD_deriv m c (y t) (hyp t ht).ne').comp t (hY t)).mul_const (A/S)).const_mul
      (sign:ℝ)).congr_deriv
    rw [lineDD,hYZ,hQ]
    let D := spanX p q t^2+spanY p q t^2
    have hP : 0<D := (phaseCurvature_lower p q sign low hc ⟨ht.1.le,ht.2.le⟩).1
    change (sign:ℝ)*(((spanX p q t/S*((B/A)^2-1)+2*(B/A)*(spanY p q t/S)) /
      (D/S^2))*(A/S)*(A/S)) =
      (sign:ℝ)*((B^2-A^2)*spanX p q t+2*B*A*spanY p q t)/(S*D)
    field_simp [hA.ne',hS.ne',hP.ne']
    <;> ring
  have H := OddZetaSix.B40a.convexOn_quadratic_of_lower_curvature
    (f:=f) (K:= -(low:ℝ)/(unit:ℝ)) hcont hder hder₂
    (fun t ht => by simpa [S,neg_div] using (phaseCurvature_lower p q sign low hc ⟨ht.1.le,ht.2.le⟩).2)
  apply H.congr
  intro t _
  unfold f linePrim
  dsimp only
  rw [hYZ]
  unfold y
  ring

private def shiftedPoint (p : IntPoint) (a : ℤ) : IntPoint := ⟨p.x+a,p.y⟩

private def phaseCurvatureSum (p q : IntPoint) (rows : List (ℤ × ℤ)) : Option ℤ :=
  rows.foldlM (fun total (e,m) => do
    return total + (← phaseCurvature (shiftedPoint p e) (shiftedPoint q e) (pointDelta p q) m)) 0

private theorem phaseCurvatureSum_cons (p q : IntPoint) (row : ℤ × ℤ) (rs : List (ℤ × ℤ)) :
    phaseCurvatureSum p q (row::rs) =
      (phaseCurvature (shiftedPoint p row.1) (shiftedPoint q row.1) (pointDelta p q) row.2).bind
        (fun a => (phaseCurvatureSum p q rs).map (fun b=>a+b)) := by
  have shift (rows : List (ℤ × ℤ)) (a : ℤ) :
      rows.foldlM (m:=Option) (fun total (e,m) => do
        return total + (← phaseCurvature (shiftedPoint p e) (shiftedPoint q e) (pointDelta p q) m)) a =
          (phaseCurvatureSum p q rows).map (fun b=>a+b) := by
    induction rows generalizing a with
    | nil => simp [phaseCurvatureSum]
    | cons head tail ih =>
      simp only [List.foldlM_cons]
      cases hh : phaseCurvature (shiftedPoint p head.1) (shiftedPoint q head.1) (pointDelta p q) head.2 with
      | none =>
        simp only [phaseCurvatureSum,List.foldlM_cons]
        rcases head with ⟨e,m⟩
        rw [hh]
        rfl
      | some k =>
        unfold phaseCurvatureSum
        simp only [List.foldlM_cons]
        rcases head with ⟨e,m⟩
        rw [hh]
        change tail.foldlM (m:=Option) _ (a+k) = Option.map (fun b : ℤ=>a+b)
          (tail.foldlM (m:=Option) _ (0+k))
        rw [ih,ih]
        cases phaseCurvatureSum p q tail
        · rfl
        · simp [add_assoc]
  unfold phaseCurvatureSum
  simp only [List.foldlM_cons]
  rcases row with ⟨e,m⟩
  cases phaseCurvature (shiftedPoint p e) (shiftedPoint q e) (pointDelta p q) m with
  | none => rfl
  | some k =>
    change rs.foldlM (m:=Option) _ (0+k) = Option.map (fun b : ℤ => k+b) (phaseCurvatureSum p q rs)
    rw [zero_add]
    exact shift rs k

private theorem phaseCurvatureSum_convex (p q : IntPoint) (rows : List (ℤ × ℤ)) (val : ℤ)
    (hy : 0≤p.y) (hyq : p.y<q.y) (hc : phaseCurvatureSum p q rows=some val) :
    ConvexOn ℝ (Icc 0 1) (fun t =>
      (rows.map (fun row : ℤ × ℤ => (row.2:ℝ)*
        primReal (spanX (shiftedPoint p row.1) (shiftedPoint q row.1) t/curveUnit)
          (spanY p q t/curveUnit))).sum - (val:ℝ)/(unit:ℝ)*t^2/2) := by
  induction rows generalizing val with
  | nil =>
    have e : val=0 := by simpa [phaseCurvatureSum] using hc.symm
    simpa [e] using (convexOn_const (c:=(0:ℝ)) (convex_Icc (0:ℝ) 1))
  | cons row rs ih =>
    rw [phaseCurvatureSum_cons] at hc
    cases ha : phaseCurvature (shiftedPoint p row.1) (shiftedPoint q row.1)
        (pointDelta p q) row.2 with
    | none => simp [ha] at hc
    | some a =>
      cases hb : phaseCurvatureSum p q rs with
      | none => simp [ha,hb] at hc
      | some b =>
        simp [ha,hb] at hc
        subst val
        have e : pointDelta (shiftedPoint p row.1) (shiftedPoint q row.1)=pointDelta p q := by
          unfold pointDelta shiftedPoint
          congr 1
          change q.x+row.1-(p.x+row.1)=q.x-p.x
          ring
        have ha' := signedPrim_convex (shiftedPoint p row.1) (shiftedPoint q row.1) row.2 a
          hy hyq (e.symm ▸ ha)
        apply (ha'.add (ih b hb)).congr
        intro t _
        simp only [List.map_cons,List.sum_cons,Pi.add_apply,Int.cast_add]
        rw [show spanY (shiftedPoint p row.1) (shiftedPoint q row.1) t=spanY p q t from rfl]
        ring

theorem fastPhaseSecond_convex (p q : IntPoint) (low : ℤ)
    (hy : 0≤p.y) (hyq : p.y<q.y) (hc : fastPhaseSecond p q=some low) :
    ConvexOn ℝ (Icc 0 1) (fun t =>
      phaseReal (spanX p q t/curveUnit) (spanY p q t/curveUnit) - (low:ℝ)/(unit:ℝ)*t^2/2) := by
  have H := phaseCurvatureSum_convex p q phaseEnds low hy hyq hc
  have hL : ConvexOn ℝ (Icc 0 1) (fun t => -2*(spanY p q t/curveUnit)*Real.pi) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x y hx hy a b ha hb hab
    simp only [smul_eq_mul,spanY]
    have hEq := congrArg (fun v : ℝ=>v * (-2*(p.y:ℝ)/curveUnit * Real.pi)) hab
    linear_combination -hEq
  apply (hL.add H).congr
  intro t _
  simp only [Pi.add_apply]
  rw [phaseReal_endpoints]
  have hE (r : ℤ × ℤ) : spanX (shiftedPoint p r.1) (shiftedPoint q r.1) t /(curveUnit:ℝ) =
      spanX p q t/curveUnit + (r.1:ℝ)/curveUnit := by
    unfold spanX shiftedPoint
    push_cast
    ring
  simp_rw [hE]
  ring

end OddZetaFour.G46.Analysis
