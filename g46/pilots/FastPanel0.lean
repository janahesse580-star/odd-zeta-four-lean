import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem curvature0Checked : checkSecond circles point0 point1 lower0 = true := by decide +kernel
#print axioms curvature0Checked

set_option maxHeartbeats 0 in
theorem chord0Checked : checkBoundedPanel upper0 upper1 lower0 scalarCap = true := by decide +kernel
#print axioms chord0Checked

set_option maxHeartbeats 0 in
theorem left0Bound : checkDyadicPoint point0 knots[0]! knots[1]! 0 1 = true := by decide +kernel
#print axioms left0Bound

set_option maxHeartbeats 0 in
theorem right0Bound : checkDyadicPoint point1 knots[0]! knots[1]! 1 4096 = true := by decide +kernel
#print axioms right0Bound
