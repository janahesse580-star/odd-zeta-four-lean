import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def panels006Row096 : IndexedPanel := ⟨8, 96, 97, 1, 4, 9, 32, -7125807831873542727⟩
private theorem panels006Row096Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row096 = true := by decide +kernel

private def panels006Row097 : IndexedPanel := ⟨8, 97, 98, 9, 32, 5, 16, -1734754095325145809⟩
private theorem panels006Row097Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row097 = true := by decide +kernel

private def panels006Row098 : IndexedPanel := ⟨8, 98, 99, 5, 16, 3, 8, -28872822269062793235⟩
private theorem panels006Row098Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row098 = true := by decide +kernel

private def panels006Row099 : IndexedPanel := ⟨8, 99, 100, 3, 8, 7, 16, -34879584211399857285⟩
private theorem panels006Row099Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row099 = true := by decide +kernel

private def panels006Row100 : IndexedPanel := ⟨8, 100, 101, 7, 16, 1, 2, -21214964640854758556⟩
private theorem panels006Row100Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row100 = true := by decide +kernel

private def panels006Row101 : IndexedPanel := ⟨8, 101, 102, 1, 2, 17, 32, -5881016498309855521⟩
private theorem panels006Row101Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row101 = true := by decide +kernel

private def panels006Row102 : IndexedPanel := ⟨8, 102, 103, 17, 32, 9, 16, -4102542729770001471⟩
private theorem panels006Row102Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row102 = true := by decide +kernel

private def panels006Row103 : IndexedPanel := ⟨8, 103, 104, 9, 16, 5, 8, -22479371256052024657⟩
private theorem panels006Row103Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row103 = true := by decide +kernel

private def panels006Row104 : IndexedPanel := ⟨8, 104, 105, 5, 8, 21, 32, -6986003244487902486⟩
private theorem panels006Row104Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row104 = true := by decide +kernel

private def panels006Row105 : IndexedPanel := ⟨8, 105, 106, 21, 32, 11, 16, -4170106849621148553⟩
private theorem panels006Row105Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row105 = true := by decide +kernel

private def panels006Row106 : IndexedPanel := ⟨8, 106, 107, 11, 16, 3, 4, -30379290981828646077⟩
private theorem panels006Row106Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row106 = true := by decide +kernel

private def panels006Row107 : IndexedPanel := ⟨8, 107, 108, 3, 4, 25, 32, -7331124678783599901⟩
private theorem panels006Row107Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row107 = true := by decide +kernel

private def panels006Row108 : IndexedPanel := ⟨8, 108, 109, 25, 32, 13, 16, -1705660377773997734⟩
private theorem panels006Row108Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row108 = true := by decide +kernel

private def panels006Row109 : IndexedPanel := ⟨8, 109, 110, 13, 16, 7, 8, -27743254466329607662⟩
private theorem panels006Row109Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row109 = true := by decide +kernel

private def panels006Row110 : IndexedPanel := ⟨8, 110, 111, 7, 8, 15, 16, -28667286986276355163⟩
private theorem panels006Row110Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row110 = true := by decide +kernel

private def panels006Row111 : IndexedPanel := ⟨8, 111, 112, 15, 16, 1, 1, -27501182173853206359⟩
private theorem panels006Row111Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels006Row111 = true := by decide +kernel

def panels006 : List IndexedPanel := [panels006Row096, panels006Row097, panels006Row098, panels006Row099, panels006Row100, panels006Row101, panels006Row102, panels006Row103, panels006Row104, panels006Row105, panels006Row106, panels006Row107, panels006Row108, panels006Row109, panels006Row110, panels006Row111]

theorem panels006Checked : panels006.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by
  simp only [panels006, List.all_cons, List.all_nil, panels006Row096Checked, panels006Row097Checked, panels006Row098Checked, panels006Row099Checked, panels006Row100Checked, panels006Row101Checked, panels006Row102Checked, panels006Row103Checked, panels006Row104Checked, panels006Row105Checked, panels006Row106Checked, panels006Row107Checked, panels006Row108Checked, panels006Row109Checked, panels006Row110Checked, panels006Row111Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
