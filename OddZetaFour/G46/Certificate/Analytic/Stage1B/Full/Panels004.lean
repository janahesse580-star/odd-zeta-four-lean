import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def panels004Row064 : IndexedPanel := ⟨6, 64, 65, 1, 2, 9, 16, -20080969598346102544⟩
private theorem panels004Row064Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row064 = true := by decide +kernel

private def panels004Row065 : IndexedPanel := ⟨6, 65, 66, 9, 16, 5, 8, -4486215396913300526⟩
private theorem panels004Row065Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row065 = true := by decide +kernel

private def panels004Row066 : IndexedPanel := ⟨6, 66, 67, 5, 8, 11, 16, -12468926927208747359⟩
private theorem panels004Row066Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row066 = true := by decide +kernel

private def panels004Row067 : IndexedPanel := ⟨6, 67, 68, 11, 16, 3, 4, -19788260149323358427⟩
private theorem panels004Row067Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row067 = true := by decide +kernel

private def panels004Row068 : IndexedPanel := ⟨6, 68, 69, 3, 4, 13, 16, -4564094996747239509⟩
private theorem panels004Row068Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row068 = true := by decide +kernel

private def panels004Row069 : IndexedPanel := ⟨6, 69, 70, 13, 16, 7, 8, -13096645603410637152⟩
private theorem panels004Row069Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row069 = true := by decide +kernel

private def panels004Row070 : IndexedPanel := ⟨6, 70, 71, 7, 8, 15, 16, -16953792333234992893⟩
private theorem panels004Row070Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row070 = true := by decide +kernel

private def panels004Row071 : IndexedPanel := ⟨6, 71, 72, 15, 16, 1, 1, -5294083564550692772⟩
private theorem panels004Row071Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row071 = true := by decide +kernel

private def panels004Row072 : IndexedPanel := ⟨7, 72, 73, 0, 1, 1, 32, -4319949737479260415⟩
private theorem panels004Row072Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row072 = true := by decide +kernel

private def panels004Row073 : IndexedPanel := ⟨7, 73, 74, 1, 32, 1, 16, -4520228466800526845⟩
private theorem panels004Row073Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row073 = true := by decide +kernel

private def panels004Row074 : IndexedPanel := ⟨7, 74, 75, 1, 16, 1, 8, -8246244926206684447⟩
private theorem panels004Row074Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row074 = true := by decide +kernel

private def panels004Row075 : IndexedPanel := ⟨7, 75, 76, 1, 8, 3, 16, -21605368693574128047⟩
private theorem panels004Row075Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row075 = true := by decide +kernel

private def panels004Row076 : IndexedPanel := ⟨7, 76, 77, 3, 16, 1, 4, -19059473414282474755⟩
private theorem panels004Row076Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row076 = true := by decide +kernel

private def panels004Row077 : IndexedPanel := ⟨7, 77, 78, 1, 4, 5, 16, -15123821206929556717⟩
private theorem panels004Row077Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row077 = true := by decide +kernel

private def panels004Row078 : IndexedPanel := ⟨7, 78, 79, 5, 16, 3, 8, -35172776438995440720⟩
private theorem panels004Row078Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row078 = true := by decide +kernel

private def panels004Row079 : IndexedPanel := ⟨7, 79, 80, 3, 8, 7, 16, -6935090132950466441⟩
private theorem panels004Row079Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels004Row079 = true := by decide +kernel

def panels004 : List IndexedPanel := [panels004Row064, panels004Row065, panels004Row066, panels004Row067, panels004Row068, panels004Row069, panels004Row070, panels004Row071, panels004Row072, panels004Row073, panels004Row074, panels004Row075, panels004Row076, panels004Row077, panels004Row078, panels004Row079]

theorem panels004Checked : panels004.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by
  simp only [panels004, List.all_cons, List.all_nil, panels004Row064Checked, panels004Row065Checked, panels004Row066Checked, panels004Row067Checked, panels004Row068Checked, panels004Row069Checked, panels004Row070Checked, panels004Row071Checked, panels004Row072Checked, panels004Row073Checked, panels004Row074Checked, panels004Row075Checked, panels004Row076Checked, panels004Row077Checked, panels004Row078Checked, panels004Row079Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
