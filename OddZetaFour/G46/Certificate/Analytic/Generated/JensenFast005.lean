import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaFour.G46.Certificate.Analytic.JensenFast

namespace OddZetaFour.G46.Certificate.Analytic.Generated

def jensenFast005Lowers : List Int := (energyLowers.drop 42).take 8

set_option maxHeartbeats 0 in
theorem jensenFast005Checked :
    checkFastJensenRows intCircles 42 jensenFast005Lowers = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Generated
