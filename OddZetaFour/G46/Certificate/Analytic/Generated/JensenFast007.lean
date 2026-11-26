import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.JensenFast

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenFast007Lowers : List Int := (energyLowers.drop 58).take 8

set_option maxHeartbeats 0 in
theorem jensenFast007Checked :
    checkFastJensenRows intCircles 58 jensenFast007Lowers = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Generated
