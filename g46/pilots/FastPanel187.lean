import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem curvature187Checked : checkSecond circles point14 point15 lower187 = true := by decide +kernel
#print axioms curvature187Checked

set_option maxHeartbeats 0 in
theorem chord187Checked : checkBoundedPanel upper14 upper15 lower187 scalarCap = true := by decide +kernel
#print axioms chord187Checked

set_option maxHeartbeats 0 in
theorem left187Bound : checkDyadicPoint point14 knots[16]! knots[17]! 0 1 = true := by decide +kernel
#print axioms left187Bound

set_option maxHeartbeats 0 in
theorem right187Bound : checkDyadicPoint point15 knots[16]! knots[17]! 1 1 = true := by decide +kernel
#print axioms right187Bound
