import OddZetaFour.G46.Certificate.Analytic.Generated.Data

namespace OddZetaFour.G46.Certificate.Analytic.Generated

theorem pilotConstant : checkConstant energyLowers.sum constantCap = true := by decide +kernel
theorem pilotTail : checkTail knots circles tailCap = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pilotEnergy : checkEnergyRow circles 73 (energyLowers[73]!) = true := by
  decide +kernel

#print axioms pilotConstant
#print axioms pilotTail
#print axioms pilotEnergy

end OddZetaFour.G46.Certificate.Analytic.Generated
