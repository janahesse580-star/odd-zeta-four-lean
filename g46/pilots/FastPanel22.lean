import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem curvature22Checked : checkSecond circles point2 point3 lower22 = true := by decide +kernel
#print axioms curvature22Checked

set_option maxHeartbeats 0 in
theorem chord22Checked : checkBoundedPanel upper2 upper3 lower22 scalarCap = true := by decide +kernel
#print axioms chord22Checked

set_option maxHeartbeats 0 in
theorem left22Bound : checkDyadicPoint point2 knots[0]! knots[1]! 7 8 = true := by decide +kernel
#print axioms left22Bound

set_option maxHeartbeats 0 in
theorem right22Bound : checkDyadicPoint point3 knots[0]! knots[1]! 1 1 = true := by decide +kernel
#print axioms right22Bound
