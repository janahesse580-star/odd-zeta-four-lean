import OddZetaFour.G46.Certificate.Analytic.Generated.Data

namespace OddZetaFour.G46.Certificate.Analytic.Generated

set_option maxHeartbeats 0 in
theorem pilotPanels : checkPanels knots circles scalarCap (panels.take 1) = true := by
  decide +kernel

#print axioms pilotPanels

end OddZetaFour.G46.Certificate.Analytic.Generated
