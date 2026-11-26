import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem curvature80Checked : checkSecond circles point6 point7 lower80 = true := by decide +kernel
#print axioms curvature80Checked

set_option maxHeartbeats 0 in
theorem chord80Checked : checkBoundedPanel upper6 upper7 lower80 scalarCap = true := by decide +kernel
#print axioms chord80Checked

set_option maxHeartbeats 0 in
theorem left80Bound : checkDyadicPoint point6 knots[7]! knots[8]! 7 16 = true := by decide +kernel
#print axioms left80Bound

set_option maxHeartbeats 0 in
theorem right80Bound : checkDyadicPoint point7 knots[7]! knots[8]! 1 2 = true := by decide +kernel
#print axioms right80Bound
