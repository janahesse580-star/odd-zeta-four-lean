import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem endpoint0Checked : checkEndpointUpper trans circles point0 upper0 = true := by decide +kernel
#print axioms endpoint0Checked
