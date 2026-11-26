/- Generated from the frozen G46 certificate by g46/generate_arithmetic_aggregate.py. -/
import OddZetaFour.G46.Certificate.ArithmeticSummary
import OddZetaFour.G46.Certificate.Generated.Small032
import OddZetaFour.G46.Certificate.Generated.Small033
import OddZetaFour.G46.Certificate.Generated.Small034
import OddZetaFour.G46.Certificate.Generated.Small035
import OddZetaFour.G46.Certificate.Generated.Small036
import OddZetaFour.G46.Certificate.Generated.Small037
import OddZetaFour.G46.Certificate.Generated.Small038
import OddZetaFour.G46.Certificate.Generated.Small039
import OddZetaFour.G46.Certificate.Generated.Small040
import OddZetaFour.G46.Certificate.Generated.Small041
import OddZetaFour.G46.Certificate.Generated.Small042
import OddZetaFour.G46.Certificate.Generated.Small043
import OddZetaFour.G46.Certificate.Generated.Small044
import OddZetaFour.G46.Certificate.Generated.Small045
import OddZetaFour.G46.Certificate.Generated.Small046
import OddZetaFour.G46.Certificate.Generated.Small047

namespace OddZetaFour.G46.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem small032_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨36, 73⟩ ⟨25, 52⟩ small032 = true := by
  decide +kernel

private theorem small032_upper : smallUnits small032 = 280751149842119 := by
  decide +kernel

private theorem small033_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨37, 72⟩ ⟨36, 73⟩ small033 = true := by
  decide +kernel

private theorem small033_upper : smallUnits small033 = 1068194866403532 := by
  decide +kernel

private theorem small034_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨28, 53⟩ ⟨37, 72⟩ small034 = true := by
  decide +kernel

private theorem small034_upper : smallUnits small034 = 987194841681617 := by
  decide +kernel

private theorem small035_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨19, 35⟩ ⟨28, 53⟩ small035 = true := by
  decide +kernel

private theorem small035_upper : smallUnits small035 = 521236997715215 := by
  decide +kernel

private theorem small036_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨24, 43⟩ ⟨19, 35⟩ small036 = true := by
  decide +kernel

private theorem small036_upper : smallUnits small036 = 526742101504730 := by
  decide +kernel

private theorem small037_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨43, 75⟩ ⟨24, 43⟩ small037 = true := by
  decide +kernel

private theorem small037_upper : smallUnits small037 = 499803194446498 := by
  decide +kernel

private theorem small038_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨37, 63⟩ ⟨43, 75⟩ small038 = true := by
  decide +kernel

private theorem small038_upper : smallUnits small038 = 748908745565191 := by
  decide +kernel

private theorem small039_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨35, 58⟩ ⟨37, 63⟩ small039 = true := by
  decide +kernel

private theorem small039_upper : smallUnits small039 = 639682789831556 := by
  decide +kernel

private theorem small040_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨21, 34⟩ ⟨35, 58⟩ small040 = true := by
  decide +kernel

private theorem small040_upper : smallUnits small040 = 592823795864918 := by
  decide +kernel

private theorem small041_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨31, 49⟩ ⟨21, 34⟩ small041 = true := by
  decide +kernel

private theorem small041_upper : smallUnits small041 = 547327694062792 := by
  decide +kernel

private theorem small042_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨57, 88⟩ ⟨31, 49⟩ small042 = true := by
  decide +kernel

private theorem small042_upper : smallUnits small042 = 678249508725140 := by
  decide +kernel

private theorem small043_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨41, 62⟩ ⟨57, 88⟩ small043 = true := by
  decide +kernel

private theorem small043_upper : smallUnits small043 = 563935407348151 := by
  decide +kernel

private theorem small044_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨40, 59⟩ ⟨41, 62⟩ small044 = true := by
  decide +kernel

private theorem small044_upper : smallUnits small044 = 706688290617693 := by
  decide +kernel

private theorem small045_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨43, 62⟩ ⟨40, 59⟩ small045 = true := by
  decide +kernel

private theorem small045_upper : smallUnits small045 = 552101040101217 := by
  decide +kernel

private theorem small046_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨63, 89⟩ ⟨43, 62⟩ small046 = true := by
  decide +kernel

private theorem small046_upper : smallUnits small046 = 461888724664695 := by
  decide +kernel

private theorem small047_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨47, 65⟩ ⟨63, 89⟩ small047 = true := by
  decide +kernel

private theorem small047_upper : smallUnits small047 = 627792675752994 := by
  decide +kernel

def smallGroup002 : List SmallRow := [small032, small033, small034, small035, small036, small037, small038, small039, small040, small041, small042, small043, small044, small045, small046, small047].flatten

theorem smallGroup002_checked : smallGroup002.all checkSmallRow = true := by
  simp only [smallGroup002, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append, small032_checked,
    small033_checked, small034_checked, small035_checked, small036_checked, small037_checked, small038_checked,
    small039_checked, small040_checked, small041_checked, small042_checked, small043_checked, small044_checked,
    small045_checked, small046_checked, small047_checked, Bool.and_true]

theorem smallGroup002_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨47, 65⟩ ⟨25, 52⟩ smallGroup002 = true := by
  simpa only [smallGroup002, List.flatten_cons, List.flatten_nil, List.append_nil] using
    (checkBandChain_append small032_chain (checkBandChain_append small033_chain (checkBandChain_append small034_chain (checkBandChain_append small035_chain (checkBandChain_append small036_chain (checkBandChain_append small037_chain (checkBandChain_append small038_chain (checkBandChain_append small039_chain (checkBandChain_append small040_chain (checkBandChain_append small041_chain (checkBandChain_append small042_chain (checkBandChain_append small043_chain (checkBandChain_append small044_chain (checkBandChain_append small045_chain (checkBandChain_append small046_chain (small047_chain))))))))))))))))

theorem smallGroup002_upper : smallUnits smallGroup002 = 10003321824128058 := by
  simp only [smallGroup002, List.flatten_cons, List.flatten_nil, List.append_nil, smallUnits_append, small032_upper,
    small033_upper, small034_upper, small035_upper, small036_upper, small037_upper, small038_upper,
    small039_upper, small040_upper, small041_upper, small042_upper, small043_upper, small044_upper,
    small045_upper, small046_upper, small047_upper] <;> decide +kernel


end OddZetaFour.G46.Certificate
