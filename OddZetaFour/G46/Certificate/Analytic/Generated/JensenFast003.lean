import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.JensenFast

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenFast003Lowers : List Int := (energyLowers.drop 26).take 8

set_option maxHeartbeats 0 in
theorem jensenFast003Checked :
    checkFastJensenRows intCircles 26 jensenFast003Lowers = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Generated
