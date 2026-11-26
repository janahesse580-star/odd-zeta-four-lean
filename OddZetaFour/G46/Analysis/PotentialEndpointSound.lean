import OddZetaFour.G46.Analysis.IntervalSound
import OddZetaFour.G46.Analysis.FixedCircleField
import OddZetaFour.G46.Analysis.PanelCoverage

/-! The squared distances and outward logarithms in the checked endpoints. -/

noncomputable section
namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open OddZetaSix.B40a (circlePotential)
open private circleLogUpper scale4 circleShift from OddZetaFour.G46.Certificate.Analytic.FastGeometry

private theorem curve_pos : (0:ℝ) < curveUnit := by norm_num [curveUnit]
private theorem circle_pos : (0:ℝ) < circleUnit := by norm_num [circleUnit]
private theorem mass_pos : (0:ℝ) < circleMassUnit := by norm_num [circleMassUnit]
private theorem shift_pos : 0 < circleShift := by decide
private theorem hscale : 0 < scale4 := by decide
private theorem shift_real : (circleShift:ℝ) = (curveUnit:ℝ)^2/circleUnit := by
  norm_num [circleShift,curveUnit,circleUnit]

private theorem circleLogUpper_sound {t : FastTrans}
    (hlog : ∀ {x : ℤ}, 0 < x → unit*Real.log ((x:ℝ)/unit) ≤ (t.logUpperPoint x:ℝ))
    (p : IntPoint) (c : FastCircle) (hc : 0 < c.radius) :
    unit*(2*circlePotential (fixedCircleCenter c) (fixedCircleRadius c) ((pointComplex p)^2)) ≤
      (circleLogUpper t (p.x*p.x-p.y*p.y) (2*p.x*p.y) c:ℝ) := by
  let a := p.x*p.x-p.y*p.y-c.x*circleShift
  let b := 2*p.x*p.y-c.y*circleShift
  let d := max (a*a+b*b) ((c.radius*circleShift)^2)
  let u := ceilDiv (d*unit) scale4
  have hd : 0 < d := (pow_pos (mul_pos hc shift_pos) _).trans_le (le_max_right _ _)
  have hR : (0:ℝ) < (d:ℝ)/scale4 :=
    div_pos (by exact_mod_cast hd) (by exact_mod_cast hscale)
  have hU : (d:ℝ)/scale4 ≤ (u:ℝ)/unit := by
    apply (le_div_iff₀ unit_pos).2
    have h := int_div_le_ceil (d*unit) scale4 hscale
    push_cast at h
    calc
      _ = (d:ℝ)*(unit:ℝ)/(scale4:ℝ) := by ring
      _ ≤ _ := h
  have hu : 0 < u := by
    exact_mod_cast ((div_pos_iff_of_pos_right unit_pos).mp (hR.trans_le hU))
  let z := (pointComplex p)^2 - fixedCircleCenter c
  let R := fixedCircleRadius c
  have hre : z.re = (a:ℝ)/(curveUnit:ℝ)^2 := by
    unfold z pointComplex pointRealX pointRealY fixedCircleCenter a
    simp only [pow_two,Complex.sub_re,Complex.mul_re,
      Int.cast_mul,Int.cast_sub,shift_real]
    field_simp [curve_pos.ne',circle_pos.ne'] <;> ring
  have him : z.im = (b:ℝ)/(curveUnit:ℝ)^2 := by
    unfold z pointComplex pointRealX pointRealY fixedCircleCenter b
    simp only [pow_two,Complex.sub_im,Complex.mul_im,
      Int.cast_mul,Int.cast_sub,Int.cast_ofNat,shift_real]
    field_simp [curve_pos.ne',circle_pos.ne'] <;> ring
  have hr : R = (↑(c.radius*circleShift):ℝ)/(curveUnit:ℝ)^2 := by
    unfold R fixedCircleRadius
    rw [Int.cast_mul,shift_real]
    field_simp [curve_pos.ne',circle_pos.ne']
  have he : (d:ℝ)/scale4 = (max ‖z‖ R)^2 := by
    have hs : (0:ℝ) ≤ scale4 := by exact_mod_cast hscale.le
    have hRP : 0 < R := div_pos (by exact_mod_cast hc) circle_pos
    have hv : (max ‖z‖ R)^2 = max (‖z‖^2) (R^2) := by
      rcases le_total ‖z‖ R with h|h
      · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h _)]
      · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ hRP.le h _)]
    rw [hv,Complex.sq_norm,Complex.normSq_apply,hre,him,hr]
    unfold d
    push_cast
    rw [←max_div_div_right hs]
    congr 1 <;> (unfold scale4; push_cast; field_simp [curve_pos.ne'] <;> ring)
  have hpot : 2*circlePotential (fixedCircleCenter c) R ((pointComplex p)^2) =
      Real.log ((d:ℝ)/scale4) := by
    rw [he,Real.log_pow,circlePotential,max_comm R]
    norm_num [z]
  rw [hpot]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log hR hU) unit_pos.le).trans
    (hlog hu)

theorem fastCircleEndpoint_sound {t : FastTrans}
    (hlog : ∀ {x : ℤ}, 0 < x → unit*Real.log ((x:ℝ)/unit) ≤ (t.logUpperPoint x:ℝ))
    (cs : List FastCircle) (p : IntPoint) (hc : ∀ c ∈ cs, 0 < c.radius ∧ 0 ≤ c.mass) :
    fixedCircleField cs ((pointComplex p)^2) ≤ (fastCircleEndpoint t cs p:ℝ)/unit := by
  let l := fun c : FastCircle =>
    circleLogUpper t (p.x*p.x-p.y*p.y) (2*p.x*p.y) c
  let s := (cs.map (fun c => c.mass*(l c+l c.reflected))).sum
  have hpair (c : FastCircle) (hm : c ∈ cs) :
      unit*fixedCirclePair c ((pointComplex p)^2) ≤
        (↑(c.mass*(l c+l c.reflected)):ℝ) := by
    have h₁ := circleLogUpper_sound hlog p c (hc c hm).1
    have h₂ := circleLogUpper_sound hlog p c.reflected (hc c hm).1
    have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
      (show (0:ℝ) ≤ c.mass by exact_mod_cast (hc c hm).2)
    unfold fixedCirclePair
    push_cast
    dsimp [l]
    linear_combination h
  have hs : unit*(cs.map (fun c => fixedCirclePair c ((pointComplex p)^2))).sum ≤ (s:ℝ) := by
    have H := List.sum_le_sum (l := cs) (fun c hc => hpair c hc)
    push_cast at H
    have hcast : (s:ℝ) = (cs.map (fun c => (c.mass:ℝ)*((l c:ℝ)+(l c.reflected:ℝ)))).sum := by
      unfold s
      push_cast
      rw [List.map_map]
      apply congrArg List.sum
      apply congrArg (fun f : FastCircle → ℝ => cs.map f)
      funext c
      simp only [Function.comp_apply,Int.cast_mul,Int.cast_add]
    rw [hcast]
    simpa only [List.sum_map_mul_left] using H
  have he (l' : List FastCircle) (b : ℤ) :
      (l'.foldl (fun a c => a+c.mass*(l c+l c.reflected)) b) =
        b+(l'.map (fun c => c.mass*(l c+l c.reflected))).sum := by
    induction l' generalizing b with
    | nil => simp
    | cons c cs ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
  have hd : 0 < 92*circleMassUnit := by norm_num [circleMassUnit]
  have hceil := int_div_le_ceil (70*s) (92*circleMassUnit) hd
  rw [fastCircleEndpoint,he,zero_add]
  apply (le_div_iff₀ unit_pos).2
  unfold fixedCircleField
  have hh : 0 ≤ (70:ℝ)/(92*circleMassUnit) :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) mass_pos.le)
  have H := mul_le_mul_of_nonneg_left hs hh
  push_cast at hceil
  change _ ≤ (ceilDiv (70*s) (92*circleMassUnit):ℝ)
  calc
    _ = (70:ℝ)/(92*circleMassUnit) *
        (unit*(cs.map (fun c => fixedCirclePair c ((pointComplex p)^2))).sum) := by ring
    _ ≤ (70:ℝ)/(92*circleMassUnit)*(s:ℝ) := H
    _ = 70*(s:ℝ)/(92*circleMassUnit) := by ring
    _ ≤ _ := hceil

end OddZetaFour.G46.Analysis
