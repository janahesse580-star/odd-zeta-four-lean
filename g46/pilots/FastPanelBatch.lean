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
theorem curvature22Checked : checkSecond circles point2 point3 lower22 = true := by decide +kernel
#print axioms curvature22Checked

set_option maxHeartbeats 0 in
theorem chord22Checked : checkBoundedPanel upper2 upper3 lower22 scalarCap = true := by decide +kernel
#print axioms chord22Checked

set_option maxHeartbeats 0 in
theorem curvature51Checked : checkSecond circles point4 point5 lower51 = true := by decide +kernel
#print axioms curvature51Checked

set_option maxHeartbeats 0 in
theorem chord51Checked : checkBoundedPanel upper4 upper5 lower51 scalarCap = true := by decide +kernel
#print axioms chord51Checked

set_option maxHeartbeats 0 in
theorem curvature80Checked : checkSecond circles point6 point7 lower80 = true := by decide +kernel
#print axioms curvature80Checked

set_option maxHeartbeats 0 in
theorem chord80Checked : checkBoundedPanel upper6 upper7 lower80 scalarCap = true := by decide +kernel
#print axioms chord80Checked

set_option maxHeartbeats 0 in
theorem curvature105Checked : checkSecond circles point8 point9 lower105 = true := by decide +kernel
#print axioms curvature105Checked

set_option maxHeartbeats 0 in
theorem chord105Checked : checkBoundedPanel upper8 upper9 lower105 scalarCap = true := by decide +kernel
#print axioms chord105Checked

set_option maxHeartbeats 0 in
theorem curvature129Checked : checkSecond circles point10 point11 lower129 = true := by decide +kernel
#print axioms curvature129Checked

set_option maxHeartbeats 0 in
theorem chord129Checked : checkBoundedPanel upper10 upper11 lower129 scalarCap = true := by decide +kernel
#print axioms chord129Checked

set_option maxHeartbeats 0 in
theorem curvature152Checked : checkSecond circles point12 point13 lower152 = true := by decide +kernel
#print axioms curvature152Checked

set_option maxHeartbeats 0 in
theorem chord152Checked : checkBoundedPanel upper12 upper13 lower152 scalarCap = true := by decide +kernel
#print axioms chord152Checked

set_option maxHeartbeats 0 in
theorem curvature187Checked : checkSecond circles point14 point15 lower187 = true := by decide +kernel
#print axioms curvature187Checked

set_option maxHeartbeats 0 in
theorem chord187Checked : checkBoundedPanel upper14 upper15 lower187 scalarCap = true := by decide +kernel
#print axioms chord187Checked
