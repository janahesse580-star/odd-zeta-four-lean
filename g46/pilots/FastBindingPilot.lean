import OddZetaFour.G46.Certificate.Analytic.Generated.Data
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem knotsBound : checkIntegerKnots OddZetaFour.G46.Certificate.Analytic.Generated.knots knots = true := by decide +kernel
#print axioms knotsBound

set_option maxHeartbeats 0 in
theorem circlesBound : checkIntegerCircles OddZetaFour.G46.Certificate.Analytic.Generated.circles circles = true := by decide +kernel
#print axioms circlesBound

set_option maxHeartbeats 0 in
theorem left0Bound : checkDyadicPoint point0 knots[0]! knots[1]! 0 1 = true := by decide +kernel
#print axioms left0Bound

set_option maxHeartbeats 0 in
theorem right0Bound : checkDyadicPoint point1 knots[0]! knots[1]! 1 4096 = true := by decide +kernel
#print axioms right0Bound

set_option maxHeartbeats 0 in
theorem left22Bound : checkDyadicPoint point2 knots[0]! knots[1]! 7 8 = true := by decide +kernel
#print axioms left22Bound

set_option maxHeartbeats 0 in
theorem right22Bound : checkDyadicPoint point3 knots[0]! knots[1]! 1 1 = true := by decide +kernel
#print axioms right22Bound

set_option maxHeartbeats 0 in
theorem left51Bound : checkDyadicPoint point4 knots[5]! knots[6]! 5 8 = true := by decide +kernel
#print axioms left51Bound

set_option maxHeartbeats 0 in
theorem right51Bound : checkDyadicPoint point5 knots[5]! knots[6]! 11 16 = true := by decide +kernel
#print axioms right51Bound

set_option maxHeartbeats 0 in
theorem left80Bound : checkDyadicPoint point6 knots[7]! knots[8]! 7 16 = true := by decide +kernel
#print axioms left80Bound

set_option maxHeartbeats 0 in
theorem right80Bound : checkDyadicPoint point7 knots[7]! knots[8]! 1 2 = true := by decide +kernel
#print axioms right80Bound

set_option maxHeartbeats 0 in
theorem left105Bound : checkDyadicPoint point8 knots[8]! knots[9]! 21 32 = true := by decide +kernel
#print axioms left105Bound

set_option maxHeartbeats 0 in
theorem right105Bound : checkDyadicPoint point9 knots[8]! knots[9]! 11 16 = true := by decide +kernel
#print axioms right105Bound

set_option maxHeartbeats 0 in
theorem left129Bound : checkDyadicPoint point10 knots[9]! knots[10]! 11 16 = true := by decide +kernel
#print axioms left129Bound

set_option maxHeartbeats 0 in
theorem right129Bound : checkDyadicPoint point11 knots[9]! knots[10]! 3 4 = true := by decide +kernel
#print axioms right129Bound

set_option maxHeartbeats 0 in
theorem left152Bound : checkDyadicPoint point12 knots[10]! knots[11]! 9 16 = true := by decide +kernel
#print axioms left152Bound

set_option maxHeartbeats 0 in
theorem right152Bound : checkDyadicPoint point13 knots[10]! knots[11]! 19 32 = true := by decide +kernel
#print axioms right152Bound

set_option maxHeartbeats 0 in
theorem left187Bound : checkDyadicPoint point14 knots[16]! knots[17]! 0 1 = true := by decide +kernel
#print axioms left187Bound

set_option maxHeartbeats 0 in
theorem right187Bound : checkDyadicPoint point15 knots[16]! knots[17]! 1 1 = true := by decide +kernel
#print axioms right187Bound
