import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B

/-- Exact sum of the certified 74 Jensen row lower bounds, in fixed-point units. -/
def jensenLower : Int := -78600638486099570301

theorem jensenCount :
    Generated.energyLowers.length = Generated.intCircles.length := by
  decide +kernel

theorem jensenSum : Generated.energyLowers.sum = jensenLower := by
  decide +kernel

/-- The Jensen and endpoint checkers consume the same 74 exact integer circles. -/
theorem jensenCirclesAgree :
    Generated.intCircles = circles.map
      (fun c => (⟨c.x, c.y, c.radius, c.mass⟩ : IntCircle)) := by
  rfl

theorem rawWitnessGeometryChecked : checkGeometry Generated.knots Generated.circles = true := by
  decide +kernel

/-- Recompute the analytic constant using the checked energy lower sum and the
reference fixed-point logarithm, without importing a proposed value as fact. -/
theorem constantChecked : checkConstant jensenLower constantCap = true := by
  decide +kernel

theorem constantSlack :
    constantCap - Generated.constantCap = 988639074 := by
  decide +kernel

/-- The unchanged vertical ray starts at the last raw contour knot. -/
theorem rayChecked : checkTail Generated.knots Generated.circles Generated.tailCap = true := by
  decide +kernel

theorem constantAndScalar : constantCap + scalarCap = analyticCap := by
  decide +kernel

theorem analyticRateExact :
    (analyticCap : ℚ) / (unit : ℚ) = (-6110891966 / 1000000000 : ℚ) := by
  decide +kernel

theorem analyticRateLeAssembly :
    (analyticCap : ℚ) / (unit : ℚ) ≤ (-6110 / 1000 : ℚ) := by
  rewrite [analyticRateExact]
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Stage1B

