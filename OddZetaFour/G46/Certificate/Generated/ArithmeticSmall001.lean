/- Generated from the frozen G46 certificate by g46/generate_arithmetic_aggregate.py. -/
import OddZetaFour.G46.Certificate.ArithmeticSummary
import OddZetaFour.G46.Certificate.Generated.Small016
import OddZetaFour.G46.Certificate.Generated.Small017
import OddZetaFour.G46.Certificate.Generated.Small018
import OddZetaFour.G46.Certificate.Generated.Small019
import OddZetaFour.G46.Certificate.Generated.Small020
import OddZetaFour.G46.Certificate.Generated.Small021
import OddZetaFour.G46.Certificate.Generated.Small022
import OddZetaFour.G46.Certificate.Generated.Small023
import OddZetaFour.G46.Certificate.Generated.Small024
import OddZetaFour.G46.Certificate.Generated.Small025
import OddZetaFour.G46.Certificate.Generated.Small026
import OddZetaFour.G46.Certificate.Generated.Small027
import OddZetaFour.G46.Certificate.Generated.Small028
import OddZetaFour.G46.Certificate.Generated.Small029
import OddZetaFour.G46.Certificate.Generated.Small030
import OddZetaFour.G46.Certificate.Generated.Small031

namespace OddZetaFour.G46.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem small016_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨9, 35⟩ ⟨20, 83⟩ small016 = true := by
  decide +kernel

private theorem small016_upper : smallUnits small016 = 651812884636117 := by
  decide +kernel

private theorem small017_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨13, 48⟩ ⟨9, 35⟩ small017 = true := by
  decide +kernel

private theorem small017_upper : smallUnits small017 = 586418726265283 := by
  decide +kernel

private theorem small018_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨2, 7⟩ ⟨13, 48⟩ small018 = true := by
  decide +kernel

private theorem small018_upper : smallUnits small018 = 769828253321324 := by
  decide +kernel

private theorem small019_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨19, 63⟩ ⟨2, 7⟩ small019 = true := by
  decide +kernel

private theorem small019_upper : smallUnits small019 = 773410311776511 := by
  decide +kernel

private theorem small020_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨6, 19⟩ ⟨19, 63⟩ small020 = true := by
  decide +kernel

private theorem small020_upper : smallUnits small020 = 722289702499902 := by
  decide +kernel

private theorem small021_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨25, 76⟩ ⟨6, 19⟩ small021 = true := by
  decide +kernel

private theorem small021_upper : smallUnits small021 = 730867903270596 := by
  decide +kernel

private theorem small022_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨25, 72⟩ ⟨25, 76⟩ small022 = true := by
  decide +kernel

private theorem small022_upper : smallUnits small022 = 904471834556412 := by
  decide +kernel

private theorem small023_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨13, 36⟩ ⟨25, 72⟩ small023 = true := by
  decide +kernel

private theorem small023_upper : smallUnits small023 = 374321708131944 := by
  decide +kernel

private theorem small024_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨23, 61⟩ ⟨13, 36⟩ small024 = true := by
  decide +kernel

private theorem small024_upper : smallUnits small024 = 840942454853110 := by
  decide +kernel

private theorem small025_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨9, 23⟩ ⟨23, 61⟩ small025 = true := by
  decide +kernel

private theorem small025_upper : smallUnits small025 = 816916165481852 := by
  decide +kernel

private theorem small026_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨35, 86⟩ ⟨9, 23⟩ small026 = true := by
  decide +kernel

private theorem small026_upper : smallUnits small026 = 596904474743054 := by
  decide +kernel

private theorem small027_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨30, 71⟩ ⟨35, 86⟩ small027 = true := by
  decide +kernel

private theorem small027_upper : smallUnits small027 = 586386277262375 := by
  decide +kernel

private theorem small028_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨31, 71⟩ ⟨30, 71⟩ small028 = true := by
  decide +kernel

private theorem small028_upper : smallUnits small028 = 704604582227935 := by
  decide +kernel

private theorem small029_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨14, 31⟩ ⟨31, 71⟩ small029 = true := by
  decide +kernel

private theorem small029_upper : smallUnits small029 = 781089966695543 := by
  decide +kernel

private theorem small030_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨34, 73⟩ ⟨14, 31⟩ small030 = true := by
  decide +kernel

private theorem small030_upper : smallUnits small030 = 689675519339888 := by
  decide +kernel

private theorem small031_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨25, 52⟩ ⟨34, 73⟩ small031 = true := by
  decide +kernel

private theorem small031_upper : smallUnits small031 = 619013746856085 := by
  decide +kernel

def smallGroup001 : List SmallRow := [small016, small017, small018, small019, small020, small021, small022, small023, small024, small025, small026, small027, small028, small029, small030, small031].flatten

theorem smallGroup001_checked : smallGroup001.all checkSmallRow = true := by
  simp only [smallGroup001, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append, small016_checked,
    small017_checked, small018_checked, small019_checked, small020_checked, small021_checked, small022_checked,
    small023_checked, small024_checked, small025_checked, small026_checked, small027_checked, small028_checked,
    small029_checked, small030_checked, small031_checked, Bool.and_true]

theorem smallGroup001_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨25, 52⟩ ⟨20, 83⟩ smallGroup001 = true := by
  simpa only [smallGroup001, List.flatten_cons, List.flatten_nil, List.append_nil] using
    (checkBandChain_append small016_chain (checkBandChain_append small017_chain (checkBandChain_append small018_chain (checkBandChain_append small019_chain (checkBandChain_append small020_chain (checkBandChain_append small021_chain (checkBandChain_append small022_chain (checkBandChain_append small023_chain (checkBandChain_append small024_chain (checkBandChain_append small025_chain (checkBandChain_append small026_chain (checkBandChain_append small027_chain (checkBandChain_append small028_chain (checkBandChain_append small029_chain (checkBandChain_append small030_chain (small031_chain))))))))))))))))

theorem smallGroup001_upper : smallUnits smallGroup001 = 11148954511917931 := by
  simp only [smallGroup001, List.flatten_cons, List.flatten_nil, List.append_nil, smallUnits_append, small016_upper,
    small017_upper, small018_upper, small019_upper, small020_upper, small021_upper, small022_upper,
    small023_upper, small024_upper, small025_upper, small026_upper, small027_upper, small028_upper,
    small029_upper, small030_upper, small031_upper] <;> decide +kernel


end OddZetaFour.G46.Certificate
