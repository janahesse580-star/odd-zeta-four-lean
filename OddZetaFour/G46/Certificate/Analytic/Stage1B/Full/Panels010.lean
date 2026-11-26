import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def panels010Row160 : IndexedPanel := ⟨10, 160, 161, 7, 8, 15, 16, -25435651760550914759⟩
private theorem panels010Row160Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row160 = true := by decide +kernel

private def panels010Row161 : IndexedPanel := ⟨10, 161, 162, 15, 16, 31, 32, -7124182869037723514⟩
private theorem panels010Row161Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row161 = true := by decide +kernel

private def panels010Row162 : IndexedPanel := ⟨10, 162, 163, 31, 32, 1, 1, -2935860232730295353⟩
private theorem panels010Row162Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row162 = true := by decide +kernel

private def panels010Row163 : IndexedPanel := ⟨11, 163, 164, 0, 1, 1, 32, -12592492626842984698⟩
private theorem panels010Row163Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row163 = true := by decide +kernel

private def panels010Row164 : IndexedPanel := ⟨11, 164, 165, 1, 32, 1, 16, -10523053856421812440⟩
private theorem panels010Row164Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row164 = true := by decide +kernel

private def panels010Row165 : IndexedPanel := ⟨11, 165, 166, 1, 16, 3, 32, -14608006849381309253⟩
private theorem panels010Row165Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row165 = true := by decide +kernel

private def panels010Row166 : IndexedPanel := ⟨11, 166, 167, 3, 32, 1, 8, -9372010252595620361⟩
private theorem panels010Row166Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row166 = true := by decide +kernel

private def panels010Row167 : IndexedPanel := ⟨11, 167, 168, 1, 8, 5, 32, -19728484332273569502⟩
private theorem panels010Row167Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row167 = true := by decide +kernel

private def panels010Row168 : IndexedPanel := ⟨11, 168, 169, 5, 32, 3, 16, -6854383666499634416⟩
private theorem panels010Row168Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row168 = true := by decide +kernel

private def panels010Row169 : IndexedPanel := ⟨11, 169, 170, 3, 16, 7, 32, -16877334990342889662⟩
private theorem panels010Row169Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row169 = true := by decide +kernel

private def panels010Row170 : IndexedPanel := ⟨11, 170, 171, 7, 32, 1, 4, -7627553251139745450⟩
private theorem panels010Row170Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row170 = true := by decide +kernel

private def panels010Row171 : IndexedPanel := ⟨11, 171, 172, 1, 4, 9, 32, -11037761860461710904⟩
private theorem panels010Row171Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row171 = true := by decide +kernel

private def panels010Row172 : IndexedPanel := ⟨11, 172, 173, 9, 32, 5, 16, -6009068766362322607⟩
private theorem panels010Row172Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row172 = true := by decide +kernel

private def panels010Row173 : IndexedPanel := ⟨11, 173, 174, 5, 16, 11, 32, -7631326134307921429⟩
private theorem panels010Row173Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row173 = true := by decide +kernel

private def panels010Row174 : IndexedPanel := ⟨11, 174, 175, 11, 32, 3, 8, -5650061063589371208⟩
private theorem panels010Row174Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row174 = true := by decide +kernel

private def panels010Row175 : IndexedPanel := ⟨11, 175, 176, 3, 8, 13, 32, -6031923545093208572⟩
private theorem panels010Row175Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels010Row175 = true := by decide +kernel

def panels010 : List IndexedPanel := [panels010Row160, panels010Row161, panels010Row162, panels010Row163, panels010Row164, panels010Row165, panels010Row166, panels010Row167, panels010Row168, panels010Row169, panels010Row170, panels010Row171, panels010Row172, panels010Row173, panels010Row174, panels010Row175]

theorem panels010Checked : panels010.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by
  simp only [panels010, List.all_cons, List.all_nil, panels010Row160Checked, panels010Row161Checked, panels010Row162Checked, panels010Row163Checked, panels010Row164Checked, panels010Row165Checked, panels010Row166Checked, panels010Row167Checked, panels010Row168Checked, panels010Row169Checked, panels010Row170Checked, panels010Row171Checked, panels010Row172Checked, panels010Row173Checked, panels010Row174Checked, panels010Row175Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
