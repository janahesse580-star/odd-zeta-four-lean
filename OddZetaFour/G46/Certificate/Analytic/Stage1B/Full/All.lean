import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Setup
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints000
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints001
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints002
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints003
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints004
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints005
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints006
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints007
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints008
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints009
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints010
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Endpoints011
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels000
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels001
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels002
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels003
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels004
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels005
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels006
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels007
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels008
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels009
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels010
import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Panels011

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem endpointRowsCover : endpointRows = endpoints000 ++ endpoints001 ++ endpoints002 ++ endpoints003 ++ endpoints004 ++ endpoints005 ++ endpoints006 ++ endpoints007 ++ endpoints008 ++ endpoints009 ++ endpoints010 ++ endpoints011 := by rfl
private theorem panelRowsCover : panelRows = panels000 ++ panels001 ++ panels002 ++ panels003 ++ panels004 ++ panels005 ++ panels006 ++ panels007 ++ panels008 ++ panels009 ++ panels010 ++ panels011 := by rfl

theorem allEndpointsChecked : endpointRows.all (checkEndpointRow trans circles) = true := by
  rewrite [endpointRowsCover]
  simp only [List.all_append, endpoints000Checked, endpoints001Checked, endpoints002Checked, endpoints003Checked, endpoints004Checked, endpoints005Checked, endpoints006Checked, endpoints007Checked, endpoints008Checked, endpoints009Checked, endpoints010Checked, endpoints011Checked, Bool.true_and]

theorem allPanelsChecked : panelRows.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by
  rewrite [panelRowsCover]
  simp only [List.all_append, panels000Checked, panels001Checked, panels002Checked, panels003Checked, panels004Checked, panels005Checked, panels006Checked, panels007Checked, panels008Checked, panels009Checked, panels010Checked, panels011Checked, Bool.true_and]

theorem endpointCheckedAt (i : Nat) (row : EndpointRow)
    (h : endpointRows[i]? = some row) : checkEndpointRow trans circles row = true :=
  List.all_eq_true.mp allEndpointsChecked row (List.mem_of_getElem? h)

theorem panelCheckedAt (i : Nat) (row : IndexedPanel)
    (h : panelRows[i]? = some row) :
    checkIndexedPanel knots endpointRows circles scalarCap row = true :=
  List.all_eq_true.mp allPanelsChecked row (List.mem_of_getElem? h)

theorem geometryChecked : IndexedGeometryChecked trans knots endpointRows circles panelRows scalarCap :=
  ⟨tableChecked, allEndpointsChecked, allPanelsChecked, coverageChecked⟩

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
