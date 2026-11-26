import OddZetaFour.G46.Certificate.Analytic.Stage1B.Data

open OddZetaFour.G46.Certificate.Analytic.Stage1B
open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0 in
theorem endpoint13Checked : checkEndpointUpper trans circles point13 upper13 = true := by decide +kernel
#print axioms endpoint13Checked
