/- Generated from the frozen G46 certificate by g46/generate_arithmetic_aggregate.py. -/
import OddZetaFour.G46.Certificate.ArithmeticSummary
import OddZetaFour.G46.Certificate.Generated.Small064
import OddZetaFour.G46.Certificate.Generated.Small065
import OddZetaFour.G46.Certificate.Generated.Small066

namespace OddZetaFour.G46.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem small064_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨41, 42⟩ ⟨51, 53⟩ small064 = true := by
  decide +kernel

private theorem small064_upper : smallUnits small064 = 892331919928133 := by
  decide +kernel

private theorem small065_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨73, 74⟩ ⟨41, 42⟩ small065 = true := by
  decide +kernel

private theorem small065_upper : smallUnits small065 = 271486552541096 := by
  decide +kernel

private theorem small066_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨1, 1⟩ ⟨73, 74⟩ small066 = true := by
  decide +kernel

private theorem small066_upper : smallUnits small066 = 692867410078034 := by
  decide +kernel

def smallGroup004 : List SmallRow := [small064, small065, small066].flatten

theorem smallGroup004_checked : smallGroup004.all checkSmallRow = true := by
  simp only [smallGroup004, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append, small064_checked,
    small065_checked, small066_checked, Bool.and_true]

theorem smallGroup004_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨1, 1⟩ ⟨51, 53⟩ smallGroup004 = true := by
  simpa only [smallGroup004, List.flatten_cons, List.flatten_nil, List.append_nil] using
    (checkBandChain_append small064_chain (checkBandChain_append small065_chain (small066_chain)))

theorem smallGroup004_upper : smallUnits smallGroup004 = 1856685882547263 := by
  simp only [smallGroup004, List.flatten_cons, List.flatten_nil, List.append_nil, smallUnits_append, small064_upper,
    small065_upper, small066_upper] <;> decide +kernel


end OddZetaFour.G46.Certificate
