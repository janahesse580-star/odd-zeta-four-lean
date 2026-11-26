import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem endpoint4Checked : checkEndpointUpper trans circles point4 upper4 = true := by decide +kernel
#print axioms endpoint4Checked
