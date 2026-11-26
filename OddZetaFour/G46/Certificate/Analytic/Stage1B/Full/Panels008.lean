import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def panels008Row128 : IndexedPanel := ⟨9, 128, 129, 5, 8, 11, 16, -32336157784728993934⟩
private theorem panels008Row128Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row128 = true := by decide +kernel

private def panels008Row129 : IndexedPanel := ⟨9, 129, 130, 11, 16, 3, 4, -35863448727799551100⟩
private theorem panels008Row129Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row129 = true := by decide +kernel

private def panels008Row130 : IndexedPanel := ⟨9, 130, 131, 3, 4, 13, 16, -29911727804094185539⟩
private theorem panels008Row130Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row130 = true := by decide +kernel

private def panels008Row131 : IndexedPanel := ⟨9, 131, 132, 13, 16, 27, 32, -4503329629409921156⟩
private theorem panels008Row131Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row131 = true := by decide +kernel

private def panels008Row132 : IndexedPanel := ⟨9, 132, 133, 27, 32, 7, 8, -7379088487936119835⟩
private theorem panels008Row132Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row132 = true := by decide +kernel

private def panels008Row133 : IndexedPanel := ⟨9, 133, 134, 7, 8, 15, 16, -16529529725274347379⟩
private theorem panels008Row133Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row133 = true := by decide +kernel

private def panels008Row134 : IndexedPanel := ⟨9, 134, 135, 15, 16, 31, 32, -7332503851718766623⟩
private theorem panels008Row134Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row134 = true := by decide +kernel

private def panels008Row135 : IndexedPanel := ⟨9, 135, 136, 31, 32, 1, 1, -3771721937349214537⟩
private theorem panels008Row135Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row135 = true := by decide +kernel

private def panels008Row136 : IndexedPanel := ⟨10, 136, 137, 0, 1, 1, 32, -3612996925922065598⟩
private theorem panels008Row136Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row136 = true := by decide +kernel

private def panels008Row137 : IndexedPanel := ⟨10, 137, 138, 1, 32, 1, 16, -10736406537760084505⟩
private theorem panels008Row137Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row137 = true := by decide +kernel

private def panels008Row138 : IndexedPanel := ⟨10, 138, 139, 1, 16, 3, 32, -2480406111844323695⟩
private theorem panels008Row138Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row138 = true := by decide +kernel

private def panels008Row139 : IndexedPanel := ⟨10, 139, 140, 3, 32, 1, 8, -4981670997233546175⟩
private theorem panels008Row139Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row139 = true := by decide +kernel

private def panels008Row140 : IndexedPanel := ⟨10, 140, 141, 1, 8, 5, 32, -7250677186706064741⟩
private theorem panels008Row140Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row140 = true := by decide +kernel

private def panels008Row141 : IndexedPanel := ⟨10, 141, 142, 5, 32, 3, 16, -1951239525460694642⟩
private theorem panels008Row141Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row141 = true := by decide +kernel

private def panels008Row142 : IndexedPanel := ⟨10, 142, 143, 3, 16, 7, 32, -5423801826383720742⟩
private theorem panels008Row142Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row142 = true := by decide +kernel

private def panels008Row143 : IndexedPanel := ⟨10, 143, 144, 7, 32, 1, 4, -7015085704533804339⟩
private theorem panels008Row143Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels008Row143 = true := by decide +kernel

def panels008 : List IndexedPanel := [panels008Row128, panels008Row129, panels008Row130, panels008Row131, panels008Row132, panels008Row133, panels008Row134, panels008Row135, panels008Row136, panels008Row137, panels008Row138, panels008Row139, panels008Row140, panels008Row141, panels008Row142, panels008Row143]

theorem panels008Checked : panels008.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by
  simp only [panels008, List.all_cons, List.all_nil, panels008Row128Checked, panels008Row129Checked, panels008Row130Checked, panels008Row131Checked, panels008Row132Checked, panels008Row133Checked, panels008Row134Checked, panels008Row135Checked, panels008Row136Checked, panels008Row137Checked, panels008Row138Checked, panels008Row139Checked, panels008Row140Checked, panels008Row141Checked, panels008Row142Checked, panels008Row143Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
