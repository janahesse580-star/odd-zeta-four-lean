import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem curvature51Checked : checkSecond circles point4 point5 lower51 = true := by decide +kernel
#print axioms curvature51Checked

set_option maxHeartbeats 0 in
theorem chord51Checked : checkBoundedPanel upper4 upper5 lower51 scalarCap = true := by decide +kernel
#print axioms chord51Checked

set_option maxHeartbeats 0 in
theorem left51Bound : checkDyadicPoint point4 knots[5]! knots[6]! 5 8 = true := by decide +kernel
#print axioms left51Bound

set_option maxHeartbeats 0 in
theorem right51Bound : checkDyadicPoint point5 knots[5]! knots[6]! 11 16 = true := by decide +kernel
#print axioms right51Bound
