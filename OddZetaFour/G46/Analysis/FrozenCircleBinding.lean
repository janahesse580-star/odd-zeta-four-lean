import OddZetaFour.G46.Analysis.FixedCircleField
import OddZetaFour.G46.Analysis.WitnessGeometry
import OddZetaFour.G46.Certificate.Analytic.Stage1B.FullCertificate

/-! Both analytic checkers describe the same weighted circle pairs. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open Certificate.Analytic.Stage1B (fullCertificateChecked)
open OddZetaSix.B40a (circlePotential)

private def asJensenCircle (c : FastCircle) : IntCircle := ⟨c.x,c.y,c.radius,c.mass⟩
private def asGeometryCircle (c : IntCircle) : FastCircle := ⟨c.x,c.y,c.radius,c.mass⟩
private theorem circleRoundTrip (c : FastCircle) :
    asGeometryCircle (asJensenCircle c) = c := by cases c; rfl

private theorem scaleAgreement : (circleUnit : ℝ) = circleScale := by norm_num [circleScale,circleUnit]
private theorem massAgreement : (circleMassUnit : ℝ) = massScale := by norm_num [circleMassUnit,massScale]

theorem frozen_fixedCircleField_eq (w : ℂ) :
    fixedCircleField Stage1B.circles w = (140/46)*potential w := by
  let F := fun c : IntCircle => fixedCirclePair (asGeometryCircle c) w
  have hA := fullCertificateChecked.circleAgreement
  change Generated.intCircles = Stage1B.circles.map asJensenCircle at hA
  have hL : Stage1B.circles.map (fun c=>fixedCirclePair c w) = Generated.intCircles.map F := by
    rw [hA,List.map_map]
    apply congrArg (fun f : FastCircle → ℝ => Stage1B.circles.map f)
    funext c
    simp only [Function.comp_apply,F,circleRoundTrip]
  unfold fixedCircleField potential
  rw [hL,←List.ofFn_getElem_eq_map,List.sum_ofFn,Fintype.sum_prod_type,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hget : Generated.intCircles.get i = Generated.intCircles[i.val] := rfl
  simp only [F,Fintype.sum_bool,rawCircle,fixedCirclePair,circleCenter,circleRadius,circleMass,
    Bool.false_eq_true,hget,Prod.fst,Prod.snd,ite_true,ite_false,fixedCircleCenter,fixedCircleRadius,
    FastCircle.reflected,asGeometryCircle,scaleAgreement,massAgreement]
  ring

theorem frozen_fixed_circles_valid (c : FastCircle) (hc : c∈Stage1B.circles) :
    0<c.radius ∧ 0≤c.mass := by
  have h : Stage1B.circles.all (fun c=> decide (0<c.radius ∧ 0≤c.mass)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h c hc)

end OddZetaFour.G46.Analysis
