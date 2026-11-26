import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenIntPilotLowers : List Int := (energyLowers.drop 66).take 8

set_option maxHeartbeats 0 in
theorem jensenIntPilot :
    checkIntEnergyRows intCircles 66 jensenIntPilotLowers = true := by
  decide +kernel

#print axioms intCircleEncoding
#print axioms jensenIntPilot

end OddZetaFour.G46.Certificate.Analytic.Generated
