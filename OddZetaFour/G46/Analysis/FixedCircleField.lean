import OddZetaFour.G46.Certificate.Analytic.FastGeometry
import OddZetaSix.B40a.Analysis.SignedCircleEnergy

/-! The physical circle field attached to a fixed-point circle list. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open OddZetaSix.B40a (circlePotential)

def fixedCircleCenter (c : FastCircle) : ℂ := ⟨(c.x:ℝ)/circleUnit,(c.y:ℝ)/circleUnit⟩
def fixedCircleRadius (c : FastCircle) : ℝ := (c.radius:ℝ)/circleUnit

def fixedCirclePair (c : FastCircle) (w : ℂ) : ℝ :=
  (c.mass:ℝ) * (2*circlePotential (fixedCircleCenter c) (fixedCircleRadius c) w +
    2*circlePotential (fixedCircleCenter c.reflected) (fixedCircleRadius c.reflected) w)

def fixedCircleField (cs : List FastCircle) (w : ℂ) : ℝ :=
  (70/(92*(circleMassUnit:ℝ))) * (cs.map (fun c => fixedCirclePair c w)).sum

private theorem fixedCenter_reflected (c : FastCircle) :
    fixedCircleCenter c.reflected = star (fixedCircleCenter c) := by
  apply Complex.ext <;> simp [fixedCircleCenter,FastCircle.reflected,Complex.conj_re,Complex.conj_im,neg_div]

private theorem circlePotential_flip (z w : ℂ) (r : ℝ) :
    circlePotential z r (star w) = circlePotential (star z) r w := by
  unfold circlePotential
  rw [show star w-z=star (w-star z) from by simp]
  exact congrArg (fun v : ℝ => Real.log (max r v)) (Complex.norm_conj (w-star z))

private theorem fixedCirclePair_conj (c : FastCircle) (w : ℂ) :
    fixedCirclePair c (star w) = fixedCirclePair c w := by
  unfold fixedCirclePair
  rw [circlePotential_flip,circlePotential_flip,fixedCenter_reflected,star_star]
  simp [fixedCircleRadius,FastCircle.reflected,add_comm]

theorem fixedCircleField_conj (cs : List FastCircle) (w : ℂ) :
    fixedCircleField cs (star w) = fixedCircleField cs w := by
  have H : (fun c : FastCircle => fixedCirclePair c (star w)) = fun c => fixedCirclePair c w :=
    funext (fun c => fixedCirclePair_conj c w)
  unfold fixedCircleField
  rw [H]

end OddZetaFour.G46.Analysis
