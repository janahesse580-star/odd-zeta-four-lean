import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

def endpoints003 := (endpointRows.drop 48).take 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem endpoints003Checked : endpoints003.all (checkEndpointRow trans circles) = true := by decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
