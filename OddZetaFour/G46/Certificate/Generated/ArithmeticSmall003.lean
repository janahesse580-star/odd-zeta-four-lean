/- Generated from the frozen G46 certificate by g46/generate_arithmetic_aggregate.py. -/
import OddZetaFour.G46.Certificate.ArithmeticSummary
import OddZetaFour.G46.Certificate.Generated.Small048
import OddZetaFour.G46.Certificate.Generated.Small049
import OddZetaFour.G46.Certificate.Generated.Small050
import OddZetaFour.G46.Certificate.Generated.Small051
import OddZetaFour.G46.Certificate.Generated.Small052
import OddZetaFour.G46.Certificate.Generated.Small053
import OddZetaFour.G46.Certificate.Generated.Small054
import OddZetaFour.G46.Certificate.Generated.Small055
import OddZetaFour.G46.Certificate.Generated.Small056
import OddZetaFour.G46.Certificate.Generated.Small057
import OddZetaFour.G46.Certificate.Generated.Small058
import OddZetaFour.G46.Certificate.Generated.Small059
import OddZetaFour.G46.Certificate.Generated.Small060
import OddZetaFour.G46.Certificate.Generated.Small061
import OddZetaFour.G46.Certificate.Generated.Small062
import OddZetaFour.G46.Certificate.Generated.Small063

namespace OddZetaFour.G46.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem small048_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨31, 42⟩ ⟨47, 65⟩ small048 = true := by
  decide +kernel

private theorem small048_upper : smallUnits small048 = 704614000064176 := by
  decide +kernel

private theorem small049_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨46, 61⟩ ⟨31, 42⟩ small049 = true := by
  decide +kernel

private theorem small049_upper : smallUnits small049 = 528664639085822 := by
  decide +kernel

private theorem small050_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨67, 87⟩ ⟨46, 61⟩ small050 = true := by
  decide +kernel

private theorem small050_upper : smallUnits small050 = 731676368463505 := by
  decide +kernel

private theorem small051_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨29, 37⟩ ⟨67, 87⟩ small051 = true := by
  decide +kernel

private theorem small051_upper : smallUnits small051 = 513045809694184 := by
  decide +kernel

private theorem small052_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨59, 74⟩ ⟨29, 37⟩ small052 = true := by
  decide +kernel

private theorem small052_upper : smallUnits small052 = 309310129847937 := by
  decide +kernel

private theorem small053_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨48, 59⟩ ⟨59, 74⟩ small053 = true := by
  decide +kernel

private theorem small053_upper : smallUnits small053 = 520286963222914 := by
  decide +kernel

private theorem small054_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨24, 29⟩ ⟨48, 59⟩ small054 = true := by
  decide +kernel

private theorem small054_upper : smallUnits small054 = 1074744589467735 := by
  decide +kernel

private theorem small055_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨70, 83⟩ ⟨24, 29⟩ small055 = true := by
  decide +kernel

private theorem small055_upper : smallUnits small055 = 1204994456833927 := by
  decide +kernel

private theorem small056_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨6, 7⟩ ⟨70, 83⟩ small056 = true := by
  decide +kernel

private theorem small056_upper : smallUnits small056 = 767996657625600 := by
  decide +kernel

private theorem small057_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨75, 86⟩ ⟨6, 7⟩ small057 = true := by
  decide +kernel

private theorem small057_upper : smallUnits small057 = 1038845754959416 := by
  decide +kernel

private theorem small058_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨63, 71⟩ ⟨75, 86⟩ small058 = true := by
  decide +kernel

private theorem small058_upper : smallUnits small058 = 839404469377561 := by
  decide +kernel

private theorem small059_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨28, 31⟩ ⟨63, 71⟩ small059 = true := by
  decide +kernel

private theorem small059_upper : smallUnits small059 = 649950974973360 := by
  decide +kernel

private theorem small060_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨56, 61⟩ ⟨28, 31⟩ small060 = true := by
  decide +kernel

private theorem small060_upper : smallUnits small060 = 844494226874477 := by
  decide +kernel

private theorem small061_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨55, 59⟩ ⟨56, 61⟩ small061 = true := by
  decide +kernel

private theorem small061_upper : smallUnits small061 = 1047449124305867 := by
  decide +kernel

private theorem small062_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨18, 19⟩ ⟨55, 59⟩ small062 = true := by
  decide +kernel

private theorem small062_upper : smallUnits small062 = 1309453910378699 := by
  decide +kernel

private theorem small063_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨51, 53⟩ ⟨18, 19⟩ small063 = true := by
  decide +kernel

private theorem small063_upper : smallUnits small063 = 935650459834612 := by
  decide +kernel

def smallGroup003 : List SmallRow := [small048, small049, small050, small051, small052, small053, small054, small055, small056, small057, small058, small059, small060, small061, small062, small063].flatten

theorem smallGroup003_checked : smallGroup003.all checkSmallRow = true := by
  simp only [smallGroup003, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append, small048_checked,
    small049_checked, small050_checked, small051_checked, small052_checked, small053_checked, small054_checked,
    small055_checked, small056_checked, small057_checked, small058_checked, small059_checked, small060_checked,
    small061_checked, small062_checked, small063_checked, Bool.and_true]

theorem smallGroup003_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨51, 53⟩ ⟨47, 65⟩ smallGroup003 = true := by
  simpa only [smallGroup003, List.flatten_cons, List.flatten_nil, List.append_nil] using
    (checkBandChain_append small048_chain (checkBandChain_append small049_chain (checkBandChain_append small050_chain (checkBandChain_append small051_chain (checkBandChain_append small052_chain (checkBandChain_append small053_chain (checkBandChain_append small054_chain (checkBandChain_append small055_chain (checkBandChain_append small056_chain (checkBandChain_append small057_chain (checkBandChain_append small058_chain (checkBandChain_append small059_chain (checkBandChain_append small060_chain (checkBandChain_append small061_chain (checkBandChain_append small062_chain (small063_chain))))))))))))))))

theorem smallGroup003_upper : smallUnits smallGroup003 = 13020582535009792 := by
  simp only [smallGroup003, List.flatten_cons, List.flatten_nil, List.append_nil, smallUnits_append, small048_upper,
    small049_upper, small050_upper, small051_upper, small052_upper, small053_upper, small054_upper,
    small055_upper, small056_upper, small057_upper, small058_upper, small059_upper, small060_upper,
    small061_upper, small062_upper, small063_upper] <;> decide +kernel


end OddZetaFour.G46.Certificate
