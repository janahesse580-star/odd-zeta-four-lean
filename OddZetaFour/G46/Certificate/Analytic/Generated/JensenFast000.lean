import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.JensenFast

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenFast000Lowers : List Int := (energyLowers.drop 0).take 9

set_option maxHeartbeats 0 in
theorem jensenFast000Checked :
    checkFastJensenRows intCircles 0 jensenFast000Lowers = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Generated
