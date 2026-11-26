import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

def panels000 := (panelRows.drop 0).take 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem panels000Checked : panels000.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
