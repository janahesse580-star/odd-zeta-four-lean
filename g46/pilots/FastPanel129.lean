import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem curvature129Checked : checkSecond circles point10 point11 lower129 = true := by decide +kernel
#print axioms curvature129Checked

set_option maxHeartbeats 0 in
theorem chord129Checked : checkBoundedPanel upper10 upper11 lower129 scalarCap = true := by decide +kernel
#print axioms chord129Checked

set_option maxHeartbeats 0 in
theorem left129Bound : checkDyadicPoint point10 knots[9]! knots[10]! 11 16 = true := by decide +kernel
#print axioms left129Bound

set_option maxHeartbeats 0 in
theorem right129Bound : checkDyadicPoint point11 knots[9]! knots[10]! 3 4 = true := by decide +kernel
#print axioms right129Bound
