import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

def endpoints001 := (endpointRows.drop 16).take 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem endpoints001Checked : endpoints001.all (checkEndpointRow trans circles) = true := by decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
