import OddZetaFour.G46.Certificate.Analytic.Generated.JensenFastAll
import OddZetaFour.G46.Certificate.Analytic.Stage1B.FiniteBridge
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.All

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B

/-- The fully checked finite analytic data of the certified measure and contour. -/
structure FiniteAnalyticCertificate : Prop where
  witnessGeometry : checkGeometry Generated.knots Generated.circles = true
  knotsEncoding : checkIntegerKnots Generated.knots knots = true
  geometryCircleEncoding : checkIntegerCircles Generated.circles circles = true
  jensenCircleEncoding : checkIntCircles Generated.circles Generated.intCircles = true
  circleAgreement : Generated.intCircles = circles.map
    (fun c => (⟨c.x, c.y, c.radius, c.mass⟩ : IntCircle))
  logConstants : checkFastLogConstants = true
  energyCount : Generated.energyLowers.length = Generated.intCircles.length
  energyRows : checkFastJensenRows Generated.intCircles 0 Generated.energyLowers = true
  energySum : Generated.energyLowers.sum = jensenLower
  constantBound : checkConstant jensenLower constantCap = true
  indexedGeometry :
    IndexedGeometryChecked trans knots Full.endpointRows circles Full.panelRows scalarCap
  ray : checkTail Generated.knots Generated.circles Generated.tailCap = true
  scalarComposition : constantCap + scalarCap = analyticCap
  exactRate : (analyticCap : ℚ) / (unit : ℚ) = (-6110891966 / 1000000000 : ℚ)
  assemblyRate : (analyticCap : ℚ) / (unit : ℚ) ≤ (-6110 / 1000 : ℚ)

theorem fullCertificateChecked : FiniteAnalyticCertificate where
  witnessGeometry := rawWitnessGeometryChecked
  knotsEncoding := Full.knotsBound
  geometryCircleEncoding := Full.circlesBound
  jensenCircleEncoding := Generated.intCircleEncoding
  circleAgreement := jensenCirclesAgree
  logConstants := fastLogConstantsChecked
  energyCount := jensenCount
  energyRows := Generated.allJensenRowsChecked
  energySum := jensenSum
  constantBound := constantChecked
  indexedGeometry := Full.geometryChecked
  ray := rayChecked
  scalarComposition := constantAndScalar
  exactRate := analyticRateExact
  assemblyRate := analyticRateLeAssembly

end OddZetaFour.G46.Certificate.Analytic.Stage1B


