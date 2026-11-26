/- Generated from the frozen G46 certificate by g46/generate_arithmetic_aggregate.py. -/
import OddZetaFour.G46.Certificate.ArithmeticSummary
import OddZetaFour.G46.Certificate.Generated.Small000
import OddZetaFour.G46.Certificate.Generated.Small001
import OddZetaFour.G46.Certificate.Generated.Small002
import OddZetaFour.G46.Certificate.Generated.Small003
import OddZetaFour.G46.Certificate.Generated.Small004
import OddZetaFour.G46.Certificate.Generated.Small005
import OddZetaFour.G46.Certificate.Generated.Small006
import OddZetaFour.G46.Certificate.Generated.Small007
import OddZetaFour.G46.Certificate.Generated.Small008
import OddZetaFour.G46.Certificate.Generated.Small009
import OddZetaFour.G46.Certificate.Generated.Small010
import OddZetaFour.G46.Certificate.Generated.Small011
import OddZetaFour.G46.Certificate.Generated.Small012
import OddZetaFour.G46.Certificate.Generated.Small013
import OddZetaFour.G46.Certificate.Generated.Small014
import OddZetaFour.G46.Certificate.Generated.Small015

namespace OddZetaFour.G46.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem small000_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨1, 51⟩ ⟨0, 1⟩ small000 = true := by
  decide +kernel

private theorem small000_upper : smallUnits small000 = 1926923170834365 := by
  decide +kernel

private theorem small001_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨1, 30⟩ ⟨1, 51⟩ small001 = true := by
  decide +kernel

private theorem small001_upper : smallUnits small001 = 1110002890970721 := by
  decide +kernel

private theorem small002_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨2, 43⟩ ⟨1, 30⟩ small002 = true := by
  decide +kernel

private theorem small002_upper : smallUnits small002 = 782437931084592 := by
  decide +kernel

private theorem small003_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨3, 49⟩ ⟨2, 43⟩ small003 = true := by
  decide +kernel

private theorem small003_upper : smallUnits small003 = 481158376932973 := by
  decide +kernel

private theorem small004_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨5, 64⟩ ⟨3, 49⟩ small004 = true := by
  decide +kernel

private theorem small004_upper : smallUnits small004 = 679393369747090 := by
  decide +kernel

private theorem small005_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨6, 65⟩ ⟨5, 64⟩ small005 = true := by
  decide +kernel

private theorem small005_upper : smallUnits small005 = 757546943478842 := by
  decide +kernel

private theorem small006_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨5, 47⟩ ⟨6, 65⟩ small006 = true := by
  decide +kernel

private theorem small006_upper : smallUnits small006 = 1029333275743462 := by
  decide +kernel

private theorem small007_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨5, 41⟩ ⟨5, 47⟩ small007 = true := by
  decide +kernel

private theorem small007_upper : smallUnits small007 = 914330635601389 := by
  decide +kernel

private theorem small008_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨3, 22⟩ ⟨5, 41⟩ small008 = true := by
  decide +kernel

private theorem small008_upper : smallUnits small008 = 807584772322562 := by
  decide +kernel

private theorem small009_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨13, 86⟩ ⟨3, 22⟩ small009 = true := by
  decide +kernel

private theorem small009_upper : smallUnits small009 = 896921707046815 := by
  decide +kernel

private theorem small010_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨15, 89⟩ ⟨13, 86⟩ small010 = true := by
  decide +kernel

private theorem small010_upper : smallUnits small010 = 624922305582372 := by
  decide +kernel

private theorem small011_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨15, 83⟩ ⟨15, 89⟩ small011 = true := by
  decide +kernel

private theorem small011_upper : smallUnits small011 = 468055997790231 := by
  decide +kernel

private theorem small012_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨8, 41⟩ ⟨15, 83⟩ small012 = true := by
  decide +kernel

private theorem small012_upper : smallUnits small012 = 886848188845865 := by
  decide +kernel

private theorem small013_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨15, 71⟩ ⟨8, 41⟩ small013 = true := by
  decide +kernel

private theorem small013_upper : smallUnits small013 = 876647343268008 := by
  decide +kernel

private theorem small014_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨16, 71⟩ ⟨15, 71⟩ small014 = true := by
  decide +kernel

private theorem small014_upper : smallUnits small014 = 862644632948375 := by
  decide +kernel

private theorem small015_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨20, 83⟩ ⟨16, 71⟩ small015 = true := by
  decide +kernel

private theorem small015_upper : smallUnits small015 = 776291682612828 := by
  decide +kernel

def smallGroup000 : List SmallRow := [small000, small001, small002, small003, small004, small005, small006, small007, small008, small009, small010, small011, small012, small013, small014, small015].flatten

theorem smallGroup000_checked : smallGroup000.all checkSmallRow = true := by
  simp only [smallGroup000, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append, small000_checked,
    small001_checked, small002_checked, small003_checked, small004_checked, small005_checked, small006_checked,
    small007_checked, small008_checked, small009_checked, small010_checked, small011_checked, small012_checked,
    small013_checked, small014_checked, small015_checked, Bool.and_true]

theorem smallGroup000_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨20, 83⟩ ⟨0, 1⟩ smallGroup000 = true := by
  simpa only [smallGroup000, List.flatten_cons, List.flatten_nil, List.append_nil] using
    (checkBandChain_append small000_chain (checkBandChain_append small001_chain (checkBandChain_append small002_chain (checkBandChain_append small003_chain (checkBandChain_append small004_chain (checkBandChain_append small005_chain (checkBandChain_append small006_chain (checkBandChain_append small007_chain (checkBandChain_append small008_chain (checkBandChain_append small009_chain (checkBandChain_append small010_chain (checkBandChain_append small011_chain (checkBandChain_append small012_chain (checkBandChain_append small013_chain (checkBandChain_append small014_chain (small015_chain))))))))))))))))

theorem smallGroup000_upper : smallUnits smallGroup000 = 13881043224810490 := by
  simp only [smallGroup000, List.flatten_cons, List.flatten_nil, List.append_nil, smallUnits_append, small000_upper,
    small001_upper, small002_upper, small003_upper, small004_upper, small005_upper, small006_upper,
    small007_upper, small008_upper, small009_upper, small010_upper, small011_upper, small012_upper,
    small013_upper, small014_upper, small015_upper] <;> decide +kernel


end OddZetaFour.G46.Certificate
