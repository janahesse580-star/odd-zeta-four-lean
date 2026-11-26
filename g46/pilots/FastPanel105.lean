import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem curvature105Checked : checkSecond circles point8 point9 lower105 = true := by decide +kernel
#print axioms curvature105Checked

set_option maxHeartbeats 0 in
theorem chord105Checked : checkBoundedPanel upper8 upper9 lower105 scalarCap = true := by decide +kernel
#print axioms chord105Checked

set_option maxHeartbeats 0 in
theorem left105Bound : checkDyadicPoint point8 knots[8]! knots[9]! 21 32 = true := by decide +kernel
#print axioms left105Bound

set_option maxHeartbeats 0 in
theorem right105Bound : checkDyadicPoint point9 knots[8]! knots[9]! 11 16 = true := by decide +kernel
#print axioms right105Bound
