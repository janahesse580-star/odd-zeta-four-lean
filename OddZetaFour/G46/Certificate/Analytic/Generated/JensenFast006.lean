import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.JensenFast

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenFast006Lowers : List Int := (energyLowers.drop 50).take 8

set_option maxHeartbeats 0 in
theorem jensenFast006Checked :
    checkFastJensenRows intCircles 50 jensenFast006Lowers = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Generated
