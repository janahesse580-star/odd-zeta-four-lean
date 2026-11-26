import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem curvature152Checked : checkSecond circles point12 point13 lower152 = true := by decide +kernel
#print axioms curvature152Checked

set_option maxHeartbeats 0 in
theorem chord152Checked : checkBoundedPanel upper12 upper13 lower152 scalarCap = true := by decide +kernel
#print axioms chord152Checked

set_option maxHeartbeats 0 in
theorem left152Bound : checkDyadicPoint point12 knots[10]! knots[11]! 9 16 = true := by decide +kernel
#print axioms left152Bound

set_option maxHeartbeats 0 in
theorem right152Bound : checkDyadicPoint point13 knots[10]! knots[11]! 19 32 = true := by decide +kernel
#print axioms right152Bound
