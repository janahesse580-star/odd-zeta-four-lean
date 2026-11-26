import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.JensenFast

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenFast008Lowers : List Int := (energyLowers.drop 66).take 8

set_option maxHeartbeats 0 in
theorem jensenFast008Checked :
    checkFastJensenRows intCircles 66 jensenFast008Lowers = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Generated
