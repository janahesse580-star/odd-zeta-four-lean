import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

def panels002 := (panelRows.drop 32).take 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem panels002Checked : panels002.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
