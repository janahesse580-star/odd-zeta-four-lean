import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.JensenFast

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenFast001Lowers : List Int := (energyLowers.drop 9).take 9

set_option maxHeartbeats 0 in
theorem jensenFast001Checked :
    checkFastJensenRows intCircles 9 jensenFast001Lowers = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Generated
