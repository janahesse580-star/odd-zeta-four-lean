import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def panels009Row144 : IndexedPanel := ⟨10, 144, 145, 1, 4, 5, 16, -34514018249137092325⟩
private theorem panels009Row144Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row144 = true := by decide +kernel

private def panels009Row145 : IndexedPanel := ⟨10, 145, 146, 5, 16, 11, 32, -7416165015697108858⟩
private theorem panels009Row145Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row145 = true := by decide +kernel

private def panels009Row146 : IndexedPanel := ⟨10, 146, 147, 11, 32, 3, 8, -1781411807851348431⟩
private theorem panels009Row146Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row146 = true := by decide +kernel

private def panels009Row147 : IndexedPanel := ⟨10, 147, 148, 3, 8, 13, 32, -5037858469735703765⟩
private theorem panels009Row147Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row147 = true := by decide +kernel

private def panels009Row148 : IndexedPanel := ⟨10, 148, 149, 13, 32, 7, 16, -7562714492569578909⟩
private theorem panels009Row148Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row148 = true := by decide +kernel

private def panels009Row149 : IndexedPanel := ⟨10, 149, 150, 7, 16, 1, 2, -34235320287525190792⟩
private theorem panels009Row149Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row149 = true := by decide +kernel

private def panels009Row150 : IndexedPanel := ⟨10, 150, 151, 1, 2, 17, 32, -6909174665716541997⟩
private theorem panels009Row150Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row150 = true := by decide +kernel

private def panels009Row151 : IndexedPanel := ⟨10, 151, 152, 17, 32, 9, 16, -1660025312144150371⟩
private theorem panels009Row151Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row151 = true := by decide +kernel

private def panels009Row152 : IndexedPanel := ⟨10, 152, 153, 9, 16, 19, 32, -4898309726139108222⟩
private theorem panels009Row152Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row152 = true := by decide +kernel

private def panels009Row153 : IndexedPanel := ⟨10, 153, 154, 19, 32, 5, 8, -6443799149641903259⟩
private theorem panels009Row153Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row153 = true := by decide +kernel

private def panels009Row154 : IndexedPanel := ⟨10, 154, 155, 5, 8, 11, 16, -26723910565692108303⟩
private theorem panels009Row154Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row154 = true := by decide +kernel

private def panels009Row155 : IndexedPanel := ⟨10, 155, 156, 11, 16, 3, 4, -32203406593757328393⟩
private theorem panels009Row155Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row155 = true := by decide +kernel

private def panels009Row156 : IndexedPanel := ⟨10, 156, 157, 3, 4, 25, 32, -4832278523904490157⟩
private theorem panels009Row156Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row156 = true := by decide +kernel

private def panels009Row157 : IndexedPanel := ⟨10, 157, 158, 25, 32, 13, 16, -3664330499275742049⟩
private theorem panels009Row157Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row157 = true := by decide +kernel

private def panels009Row158 : IndexedPanel := ⟨10, 158, 159, 13, 16, 27, 32, -1563038874609427322⟩
private theorem panels009Row158Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row158 = true := by decide +kernel

private def panels009Row159 : IndexedPanel := ⟨10, 159, 160, 27, 32, 7, 8, -6068236436164560161⟩
private theorem panels009Row159Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels009Row159 = true := by decide +kernel

def panels009 : List IndexedPanel := [panels009Row144, panels009Row145, panels009Row146, panels009Row147, panels009Row148, panels009Row149, panels009Row150, panels009Row151, panels009Row152, panels009Row153, panels009Row154, panels009Row155, panels009Row156, panels009Row157, panels009Row158, panels009Row159]

theorem panels009Checked : panels009.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by
  simp only [panels009, List.all_cons, List.all_nil, panels009Row144Checked, panels009Row145Checked, panels009Row146Checked, panels009Row147Checked, panels009Row148Checked, panels009Row149Checked, panels009Row150Checked, panels009Row151Checked, panels009Row152Checked, panels009Row153Checked, panels009Row154Checked, panels009Row155Checked, panels009Row156Checked, panels009Row157Checked, panels009Row158Checked, panels009Row159Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
