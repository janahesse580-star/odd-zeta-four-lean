import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.JensenFast

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenFast004Lowers : List Int := (energyLowers.drop 34).take 8

set_option maxHeartbeats 0 in
theorem jensenFast004Checked :
    checkFastJensenRows intCircles 34 jensenFast004Lowers = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Generated
