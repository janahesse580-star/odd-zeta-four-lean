import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def panels005Row080 : IndexedPanel := ⟨7, 80, 81, 7, 16, 1, 2, -25954482330673217310⟩
private theorem panels005Row080Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row080 = true := by decide +kernel

private def panels005Row081 : IndexedPanel := ⟨7, 81, 82, 1, 2, 9, 16, -18017926509648528579⟩
private theorem panels005Row081Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row081 = true := by decide +kernel

private def panels005Row082 : IndexedPanel := ⟨7, 82, 83, 9, 16, 5, 8, -16434887840224430510⟩
private theorem panels005Row082Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row082 = true := by decide +kernel

private def panels005Row083 : IndexedPanel := ⟨7, 83, 84, 5, 8, 11, 16, -31360986617406037113⟩
private theorem panels005Row083Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row083 = true := by decide +kernel

private def panels005Row084 : IndexedPanel := ⟨7, 84, 85, 11, 16, 3, 4, -8436300665823184466⟩
private theorem panels005Row084Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row084 = true := by decide +kernel

private def panels005Row085 : IndexedPanel := ⟨7, 85, 86, 3, 4, 25, 32, -4122518689351877676⟩
private theorem panels005Row085Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row085 = true := by decide +kernel

private def panels005Row086 : IndexedPanel := ⟨7, 86, 87, 25, 32, 13, 16, -3259173543595861296⟩
private theorem panels005Row086Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row086 = true := by decide +kernel

private def panels005Row087 : IndexedPanel := ⟨7, 87, 88, 13, 16, 7, 8, -9200135812329251430⟩
private theorem panels005Row087Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row087 = true := by decide +kernel

private def panels005Row088 : IndexedPanel := ⟨7, 88, 89, 7, 8, 15, 16, -33616037642119001362⟩
private theorem panels005Row088Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row088 = true := by decide +kernel

private def panels005Row089 : IndexedPanel := ⟨7, 89, 90, 15, 16, 1, 1, -9440797306619803940⟩
private theorem panels005Row089Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row089 = true := by decide +kernel

private def panels005Row090 : IndexedPanel := ⟨8, 90, 91, 0, 1, 1, 32, -4642229256184144044⟩
private theorem panels005Row090Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row090 = true := by decide +kernel

private def panels005Row091 : IndexedPanel := ⟨8, 91, 92, 1, 32, 1, 16, -6382105426049198144⟩
private theorem panels005Row091Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row091 = true := by decide +kernel

private def panels005Row092 : IndexedPanel := ⟨8, 92, 93, 1, 16, 1, 8, -29159251417809060673⟩
private theorem panels005Row092Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row092 = true := by decide +kernel

private def panels005Row093 : IndexedPanel := ⟨8, 93, 94, 1, 8, 5, 32, -8911088820095608522⟩
private theorem panels005Row093Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row093 = true := by decide +kernel

private def panels005Row094 : IndexedPanel := ⟨8, 94, 95, 5, 32, 3, 16, -4396336078729536350⟩
private theorem panels005Row094Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row094 = true := by decide +kernel

private def panels005Row095 : IndexedPanel := ⟨8, 95, 96, 3, 16, 1, 4, -27350653666928518251⟩
private theorem panels005Row095Checked : (checkIndexedPanel knots endpointRows circles scalarCap) panels005Row095 = true := by decide +kernel

def panels005 : List IndexedPanel := [panels005Row080, panels005Row081, panels005Row082, panels005Row083, panels005Row084, panels005Row085, panels005Row086, panels005Row087, panels005Row088, panels005Row089, panels005Row090, panels005Row091, panels005Row092, panels005Row093, panels005Row094, panels005Row095]

theorem panels005Checked : panels005.all (checkIndexedPanel knots endpointRows circles scalarCap) = true := by
  simp only [panels005, List.all_cons, List.all_nil, panels005Row080Checked, panels005Row081Checked, panels005Row082Checked, panels005Row083Checked, panels005Row084Checked, panels005Row085Checked, panels005Row086Checked, panels005Row087Checked, panels005Row088Checked, panels005Row089Checked, panels005Row090Checked, panels005Row091Checked, panels005Row092Checked, panels005Row093Checked, panels005Row094Checked, panels005Row095Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
