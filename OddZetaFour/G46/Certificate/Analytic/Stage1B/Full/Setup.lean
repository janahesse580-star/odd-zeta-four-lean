import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data
import OddZetaFour.G46.Certificate.Analytic.Generated.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem tableChecked : FastTrans.check trans = true := by decide +kernel
theorem knotsBound :
    checkIntegerKnots OddZetaFour.G46.Certificate.Analytic.Generated.knots knots = true := by
  decide +kernel
theorem circlesBound :
    checkIntegerCircles OddZetaFour.G46.Certificate.Analytic.Generated.circles circles = true := by
  decide +kernel
theorem coverageChecked : checkIndexedCoverage knots endpointRows panelRows = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
