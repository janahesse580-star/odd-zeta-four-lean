import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def panels007Row112 : IndexedPanel := ⟨9, 112, 113, 0, 1, 1, 16, -35009281935435658843⟩
private theorem panels007Row112Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row112 = true := by decide +kernel

private def panels007Row113 : IndexedPanel := ⟨9, 113, 114, 1, 16, 3, 32, -4688387558585613008⟩
private theorem panels007Row113Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row113 = true := by decide +kernel

private def panels007Row114 : IndexedPanel := ⟨9, 114, 115, 3, 32, 1, 8, -10364658346736936415⟩
private theorem panels007Row114Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row114 = true := by decide +kernel

private def panels007Row115 : IndexedPanel := ⟨9, 115, 116, 1, 8, 3, 16, -29692591584719786358⟩
private theorem panels007Row115Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row115 = true := by decide +kernel

private def panels007Row116 : IndexedPanel := ⟨9, 116, 117, 3, 16, 7, 32, -9788444021868641503⟩
private theorem panels007Row116Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row116 = true := by decide +kernel

private def panels007Row117 : IndexedPanel := ⟨9, 117, 118, 7, 32, 1, 4, -5977120672574744528⟩
private theorem panels007Row117Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row117 = true := by decide +kernel

private def panels007Row118 : IndexedPanel := ⟨9, 118, 119, 1, 4, 9, 32, -2073475038327635374⟩
private theorem panels007Row118Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row118 = true := by decide +kernel

private def panels007Row119 : IndexedPanel := ⟨9, 119, 120, 9, 32, 5, 16, -8475462157406355387⟩
private theorem panels007Row119Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row119 = true := by decide +kernel

private def panels007Row120 : IndexedPanel := ⟨9, 120, 121, 5, 16, 11, 32, -6722939574330760845⟩
private theorem panels007Row120Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row120 = true := by decide +kernel

private def panels007Row121 : IndexedPanel := ⟨9, 121, 122, 11, 32, 3, 8, -1855607337096354338⟩
private theorem panels007Row121Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row121 = true := by decide +kernel

private def panels007Row122 : IndexedPanel := ⟨9, 122, 123, 3, 8, 13, 32, -5866572892681964870⟩
private theorem panels007Row122Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row122 = true := by decide +kernel

private def panels007Row123 : IndexedPanel := ⟨9, 123, 124, 13, 32, 7, 16, -6571924021625975464⟩
private theorem panels007Row123Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row123 = true := by decide +kernel

private def panels007Row124 : IndexedPanel := ⟨9, 124, 125, 7, 16, 1, 2, -24104858520907928553⟩
private theorem panels007Row124Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row124 = true := by decide +kernel

private def panels007Row125 : IndexedPanel := ⟨9, 125, 126, 1, 2, 17, 32, -8233474937797228842⟩
private theorem panels007Row125Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row125 = true := by decide +kernel

private def panels007Row126 : IndexedPanel := ⟨9, 126, 127, 17, 32, 9, 16, -4196944909706449419⟩
private theorem panels007Row126Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row126 = true := by decide +kernel

private def panels007Row127 : IndexedPanel := ⟨9, 127, 128, 9, 16, 5, 8, -26489772718596765394⟩
private theorem panels007Row127Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels007Row127 = true := by decide +kernel

def panels007 : List IndexedPanel := [panels007Row112, panels007Row113, panels007Row114, panels007Row115, panels007Row116, panels007Row117, panels007Row118, panels007Row119, panels007Row120, panels007Row121, panels007Row122, panels007Row123, panels007Row124, panels007Row125, panels007Row126, panels007Row127]

theorem panels007Checked : panels007.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by
  simp only [panels007, List.all_cons, List.all_nil, panels007Row112Checked, panels007Row113Checked, panels007Row114Checked, panels007Row115Checked, panels007Row116Checked, panels007Row117Checked, panels007Row118Checked, panels007Row119Checked, panels007Row120Checked, panels007Row121Checked, panels007Row122Checked, panels007Row123Checked, panels007Row124Checked, panels007Row125Checked, panels007Row126Checked, panels007Row127Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
