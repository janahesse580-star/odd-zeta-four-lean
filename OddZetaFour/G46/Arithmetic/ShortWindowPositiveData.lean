import OddZetaFour.G46.Arithmetic.ShortWindowModel

namespace OddZetaFour.G46.Arithmetic

open Certificate

/-- Difference of the two quarter samples at the common double scale. -/
def shortQuarterDifference (r : ShortRow) : ℤ :=
  let D := 2*(midpointParts r.a r.b).2
  let (p₁,p₂) := shortQuarterPoints r
  shortNumeratorAt r p₂ D-shortNumeratorAt r p₁ D

def checkShortNonnegative (r : ShortRow) : Bool :=
  decide (|shortQuarterDifference r| ≤ 2*shortMidNumerator r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem shortNonnegative_checked : shortRows.all checkShortNonnegative = true := by
  decide +kernel

end OddZetaFour.G46.Arithmetic
