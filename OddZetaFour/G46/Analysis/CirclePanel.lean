import OddZetaFour.G46.Analysis.CircleCurvature
import OddZetaFour.G46.Analysis.PanelCoverage
import OddZetaFour.G46.Analysis.QuadraticConvexity
import OddZetaFour.G46.Analysis.FixedCircleField

/-! Squared distances on affine contours match the checker quartics. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic Set
open OddZetaSix.B40a (circlePotential)
open private circleShift quarticSumSq circleCurvature from OddZetaFour.G46.Certificate.Analytic.FastGeometry
open private circleQuartic from OddZetaFour.G46.Analysis.CircleCurvature

private def panelSqRe (p q : IntPoint) : Quadratic :=
  let dx := q.x-p.x
  let dy := q.y-p.y
  ⟨p.x*p.x-p.y*p.y,2*(p.x*dx-p.y*dy),dx*dx-dy*dy⟩

private def panelSqIm (p q : IntPoint) : Quadratic :=
  let dx := q.x-p.x
  let dy := q.y-p.y
  ⟨2*p.x*p.y,2*(p.x*dy+p.y*dx),2*dx*dy⟩

private theorem circleShift_exact : (circleShift:ℝ)=(curveUnit:ℝ)^2/(circleUnit:ℝ) := by
  norm_num [circleShift,curveUnit,circleUnit]

private theorem square_dist_exact (p q : IntPoint) (c : FastCircle) (t : ℝ) :
    quarticValue (circleQuartic (panelSqRe p q) (panelSqIm p q) c) t =
      (curveUnit:ℝ)^4 * ‖(segment (pointComplex p) (pointComplex q) t)^2-fixedCircleCenter c‖^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    pow_two (segment (pointComplex p) (pointComplex q) t)]
  simp only [circleQuartic,quarticSumSq,quarticValue,panelSqRe,panelSqIm,fixedCircleCenter,
    Complex.sub_re,Complex.sub_im,segment,Complex.real_smul,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero, pointComplex_re,
    Complex.add_im,Complex.mul_im,add_zero,pointComplex_im,pointRealX,pointRealY]
  push_cast
  rw [circleShift_exact]
  have hs : (curveUnit:ℝ)≠0 := by norm_num [curveUnit]
  field_simp [hs]
  ring

theorem circle_panel_convex (p q : IntPoint) (c : FastCircle) (hr : 0<c.radius) :
    ConvexOn ℝ (Icc 0 1) (fun t =>
      2*circlePotential (fixedCircleCenter c) (fixedCircleRadius c)
        ((segment (pointComplex p) (pointComplex q) t)^2)
        -(circleCurvature (panelSqRe p q) (panelSqIm p q) c:ℝ)/(unit:ℝ)*t^2/2) := by
  have H := (circleCurvature_convex (panelSqRe p q) (panelSqIm p q) c hr).add_const
    ( - Real.log ((curveUnit:ℝ)^4))
  apply H.congr
  intro t _
  let R := fixedCircleRadius c
  let d := ‖(segment (pointComplex p) (pointComplex q) t)^2-fixedCircleCenter c‖
  have hS : 0<(curveUnit:ℝ)^4 := by norm_num [curveUnit]
  have hR : 0<R := div_pos (by exact_mod_cast hr) (by norm_num [circleUnit])
  have hD : 0≤d := norm_nonneg _
  have hRadius : (((12*(c.radius*circleShift)^2:ℤ):ℝ)/12)=(curveUnit:ℝ)^4*R^2 := by
    unfold R fixedCircleRadius
    push_cast
    rw [circleShift_exact]
    ring
  simp only [Pi.add_apply]
  rw [hRadius,square_dist_exact,←mul_max_of_nonneg _ _ hS.le,
    Real.log_mul hS.ne' (by positivity : max (R^2) (d^2) ≠ 0)]
  have he : max (R^2) (d^2) = (max R d)^2 := by
    by_cases h : R≤d
    · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ hR.le h 2)]
    · have h' := le_of_not_ge h
      rw [max_eq_left h',max_eq_left (pow_le_pow_left₀ hD h' 2)]
  rw [he,Real.log_pow (max R d) 2]
  change _ = 2*Real.log (max R d) - _
  push_cast
  ring

private def twoCircle (p q : IntPoint) (c : FastCircle) (t : ℝ) : ℝ :=
  let w := (segment (pointComplex p) (pointComplex q) t)^2
  2*circlePotential (fixedCircleCenter c) (fixedCircleRadius c) w +
    2*circlePotential (fixedCircleCenter c.reflected) (fixedCircleRadius c.reflected) w

private def twoSecond (p q : IntPoint) (c : FastCircle) : ℤ :=
  circleCurvature (panelSqRe p q) (panelSqIm p q) c +
    circleCurvature (panelSqRe p q) (panelSqIm p q) c.reflected

private def circleSum (p q : IntPoint) (cs : List FastCircle) (t : ℝ) : ℝ :=
  (cs.map (fun c=> (c.mass:ℝ)*twoCircle p q c t)).sum

private def secondSum (p q : IntPoint) (cs : List FastCircle) : ℤ :=
  (cs.map (fun c=>c.mass*twoSecond p q c)).sum

private theorem circle_second_fold (p q : IntPoint) (cs : List FastCircle) (start : ℤ) :
    cs.foldl (fun total c => total+c.mass*twoSecond p q c) start =
      start+secondSum p q cs := by
  induction cs generalizing start with
  | nil => simp [secondSum]
  | cons c cs ih =>
    simp only [List.foldl_cons,ih,secondSum,List.map_cons,List.sum_cons,add_assoc]
private theorem circle_sum_convex (p q : IntPoint) (cs : List FastCircle)
    (hc : ∀ c∈cs, 0<c.radius ∧ 0≤c.mass) :
    ConvexOn ℝ (Icc 0 1) (fun t=>circleSum p q cs t -
      (secondSum p q cs:ℝ)/(unit:ℝ)*t^2/2) := by
  induction cs with
  | nil => simpa [circleSum,secondSum] using
      (convexOn_const (c:=(0:ℝ)) (convex_Icc (0:ℝ) 1))
  | cons c cs ih =>
    have h := hc c List.mem_cons_self
    have H := (circle_panel_convex p q c h.1).add
      (circle_panel_convex p q c.reflected h.1)
    have H' := H.smul (show 0≤(c.mass:ℝ) by exact_mod_cast h.2)
    apply (H'.add (ih (fun c' h'=>hc c' (List.mem_cons_of_mem _ h')))).congr
    intro t _
    simp only [circleSum,secondSum,twoSecond,twoCircle,Pi.add_apply,smul_eq_mul,
      List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul]
    ring

theorem fastCircleSecond_convex (p q : IntPoint) (cs : List FastCircle)
    (hc : ∀ c∈cs, 0<c.radius ∧ 0≤c.mass) :
    ConvexOn ℝ (Icc 0 1) (fun t =>
      fixedCircleField cs ((segment (pointComplex p) (pointComplex q) t)^2)
        -(fastCircleSecond cs p q:ℝ)/(unit:ℝ)*t^2/2) := by
  let a := (70/(92*(circleMassUnit:ℝ)))
  have hAu : 0≤a := by unfold a; norm_num [circleMassUnit]
  have H := (circle_sum_convex p q cs hc).smul hAu
  have H' : ConvexOn ℝ (Icc 0 1) (fun t =>
      fixedCircleField cs ((segment (pointComplex p) (pointComplex q) t)^2)
        -(a*((secondSum p q cs:ℝ)/(unit:ℝ)))*t^2/2) := by
    apply H.congr
    intro t _
    simp only [fixedCircleField,fixedCirclePair,circleSum,twoCircle,smul_eq_mul,a]
    ring
  apply quadraticConvex_weaken H'
  change ((70*cs.foldl (fun total c => total+c.mass*twoSecond p q c) 0 /
    (92*circleMassUnit):ℤ):ℝ)/(unit:ℝ) ≤ _
  rw [circle_second_fold,zero_add]
  have hd : 0<92*circleMassUnit := by norm_num [circleMassUnit]
  have hu : 0<(unit:ℝ) := by norm_num [unit]
  have hh := (Int.ediv_mul_le (70*secondSum p q cs) hd.ne')
  have hR : (0:ℝ)<92*(circleMassUnit:ℝ) := by exact_mod_cast hd
  have hw : (((70*secondSum p q cs/(92*circleMassUnit):ℤ):ℝ)) ≤
      70*(secondSum p q cs:ℝ)/(92*(circleMassUnit:ℝ)) := by
    apply (le_div_iff₀ hR).mpr
    exact_mod_cast hh
  refine (div_le_div_of_nonneg_right hw hu.le).trans_eq ?_
  unfold a
  ring

end OddZetaFour.G46.Analysis
