import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem endpoint5Checked : checkEndpointUpper trans circles point5 upper5 = true := by decide +kernel
#print axioms endpoint5Checked
