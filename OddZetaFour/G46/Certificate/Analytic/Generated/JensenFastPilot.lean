import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.JensenFast

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenFastPilotLowers : List Int := (energyLowers.drop 66).take 8

set_option maxHeartbeats 0 in
theorem jensenFastPilot :
    checkFastJensenRows intCircles 66 jensenFastPilotLowers = true := by
  decide +kernel

#print axioms fastLogConstantsChecked
#print axioms intCircleEncoding
#print axioms jensenFastPilot

end OddZetaFour.G46.Certificate.Analytic.Generated
