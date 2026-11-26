import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.JensenFast

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenFast002Lowers : List Int := (energyLowers.drop 18).take 8

set_option maxHeartbeats 0 in
theorem jensenFast002Checked :
    checkFastJensenRows intCircles 18 jensenFast002Lowers = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Generated
