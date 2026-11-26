import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def panels011Row176 : IndexedPanel := ⟨11, 176, 177, 13, 32, 7, 16, -2713128525501580495⟩
private theorem panels011Row176Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row176 = true := by decide +kernel

private def panels011Row177 : IndexedPanel := ⟨11, 177, 178, 7, 16, 1, 2, -23529134139888442876⟩
private theorem panels011Row177Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row177 = true := by decide +kernel

private def panels011Row178 : IndexedPanel := ⟨11, 178, 179, 1, 2, 5, 8, -14756372289843479664⟩
private theorem panels011Row178Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row178 = true := by decide +kernel

private def panels011Row179 : IndexedPanel := ⟨11, 179, 180, 5, 8, 3, 4, -3177777241247765543⟩
private theorem panels011Row179Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row179 = true := by decide +kernel

private def panels011Row180 : IndexedPanel := ⟨11, 180, 181, 3, 4, 1, 1, -10693338286920579901⟩
private theorem panels011Row180Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row180 = true := by decide +kernel

private def panels011Row181 : IndexedPanel := ⟨12, 181, 182, 0, 1, 1, 2, -84583971601638763021⟩
private theorem panels011Row181Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row181 = true := by decide +kernel

private def panels011Row182 : IndexedPanel := ⟨12, 182, 183, 1, 2, 1, 1, -33507882860707497832⟩
private theorem panels011Row182Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row182 = true := by decide +kernel

private def panels011Row183 : IndexedPanel := ⟨13, 183, 184, 0, 1, 1, 1, -755637554361540564699⟩
private theorem panels011Row183Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row183 = true := by decide +kernel

private def panels011Row184 : IndexedPanel := ⟨14, 184, 185, 0, 1, 1, 1, -2146100058315955483869⟩
private theorem panels011Row184Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row184 = true := by decide +kernel

private def panels011Row185 : IndexedPanel := ⟨15, 185, 186, 0, 1, 1, 2, -1857661482029137067259⟩
private theorem panels011Row185Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row185 = true := by decide +kernel

private def panels011Row186 : IndexedPanel := ⟨15, 186, 187, 1, 2, 1, 1, -725683742846518031201⟩
private theorem panels011Row186Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row186 = true := by decide +kernel

private def panels011Row187 : IndexedPanel := ⟨16, 187, 188, 0, 1, 1, 1, -22436805161568027609083⟩
private theorem panels011Row187Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels011Row187 = true := by decide +kernel

def panels011 : List IndexedPanel := [panels011Row176, panels011Row177, panels011Row178, panels011Row179, panels011Row180, panels011Row181, panels011Row182, panels011Row183, panels011Row184, panels011Row185, panels011Row186, panels011Row187]

theorem panels011Checked : panels011.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by
  simp only [panels011, List.all_cons, List.all_nil, panels011Row176Checked, panels011Row177Checked, panels011Row178Checked, panels011Row179Checked, panels011Row180Checked, panels011Row181Checked, panels011Row182Checked, panels011Row183Checked, panels011Row184Checked, panels011Row185Checked, panels011Row186Checked, panels011Row187Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
