/- Generated from the frozen G46 certificate by g46/generate_arithmetic_aggregate.py. -/
import OddZetaFour.G46.Certificate.ArithmeticSummary
import OddZetaFour.G46.Certificate.Generated.Middle112
import OddZetaFour.G46.Certificate.Generated.Middle113
import OddZetaFour.G46.Certificate.Generated.Middle114
import OddZetaFour.G46.Certificate.Generated.Middle115
import OddZetaFour.G46.Certificate.Generated.Middle116
import OddZetaFour.G46.Certificate.Generated.Middle117
import OddZetaFour.G46.Certificate.Generated.Middle118
import OddZetaFour.G46.Certificate.Generated.Middle119
import OddZetaFour.G46.Certificate.Generated.Middle120

namespace OddZetaFour.G46.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem middle112_chain :
    checkBandChain middleLeft middleRight ⟨71, 11⟩ ⟨88, 15⟩ middle112 = true := by
  decide +kernel

private theorem middle112_upper : upperSum middleUpper middle112 = upperRat (500036791) 13105842750 := by
  decide +kernel

private theorem middle113_chain :
    checkBandChain middleLeft middleRight ⟨57, 8⟩ ⟨71, 11⟩ middle113 = true := by
  decide +kernel

private theorem middle113_upper : upperSum middleUpper middle113 = upperRat (24138918641) 357390633600 := by
  decide +kernel

private theorem middle114_chain :
    checkBandChain middleLeft middleRight ⟨71, 9⟩ ⟨57, 8⟩ middle114 = true := by
  decide +kernel

private theorem middle114_upper : upperSum middleUpper middle114 = upperRat (6289167581) 95940028800 := by
  decide +kernel

private theorem middle115_chain :
    checkBandChain middleLeft middleRight ⟨9, 1⟩ ⟨71, 9⟩ middle115 = true := by
  decide +kernel

private theorem middle115_upper : upperSum middleUpper middle115 = upperRat (1452001303) 13656535200 := by
  decide +kernel

private theorem middle116_chain :
    checkBandChain middleLeft middleRight ⟨52, 5⟩ ⟨9, 1⟩ middle116 = true := by
  decide +kernel

private theorem middle116_upper : upperSum middleUpper middle116 = upperRat (2055259) 11592000 := by
  decide +kernel

private theorem middle117_chain :
    checkBandChain middleLeft middleRight ⟨49, 4⟩ ⟨52, 5⟩ middle117 = true := by
  decide +kernel

private theorem middle117_upper : upperSum middleUpper middle117 = upperRat (367076231) 2109744000 := by
  decide +kernel

private theorem middle118_chain :
    checkBandChain middleLeft middleRight ⟨59, 4⟩ ⟨49, 4⟩ middle118 = true := by
  decide +kernel

private theorem middle118_upper : upperSum middleUpper middle118 = upperRat (158954) 929775 := by
  decide +kernel

private theorem middle119_chain :
    checkBandChain middleLeft middleRight ⟨75, 4⟩ ⟨59, 4⟩ middle119 = true := by
  decide +kernel

private theorem middle119_upper : upperSum middleUpper middle119 = upperRat (5464477) 23184000 := by
  decide +kernel

private theorem middle120_chain :
    checkBandChain middleLeft middleRight ⟨25, 1⟩ ⟨75, 4⟩ middle120 = true := by
  decide +kernel

private theorem middle120_upper : upperSum middleUpper middle120 = upperRat (39239) 77280 := by
  decide +kernel

def middleGroup007 : List MiddleRow := [middle112, middle113, middle114, middle115, middle116, middle117, middle118, middle119, middle120].flatten

theorem middleGroup007_checked : checkFastMiddle middleGroup007 = true := by
  simp only [middleGroup007, List.flatten_cons, List.flatten_nil, List.append_nil, checkFastMiddle_append, middle112_checked,
    middle113_checked, middle114_checked, middle115_checked, middle116_checked, middle117_checked, middle118_checked,
    middle119_checked, middle120_checked, Bool.and_true]

theorem middleGroup007_chain :
    checkBandChain middleLeft middleRight ⟨25, 1⟩ ⟨88, 15⟩ middleGroup007 = true := by
  simpa only [middleGroup007, List.flatten_cons, List.flatten_nil, List.append_nil] using
    (checkBandChain_append middle112_chain (checkBandChain_append middle113_chain (checkBandChain_append middle114_chain (checkBandChain_append middle115_chain (checkBandChain_append middle116_chain (checkBandChain_append middle117_chain (checkBandChain_append middle118_chain (checkBandChain_append middle119_chain (middle120_chain)))))))))

theorem middleGroup007_upper : upperSum middleUpper middleGroup007 = upperRat (15365534860319447) 9956456313804000 := by
  simp only [middleGroup007, List.flatten_cons, List.flatten_nil, List.append_nil, upperSum_append, middle112_upper,
    middle113_upper, middle114_upper, middle115_upper, middle116_upper, middle117_upper, middle118_upper,
    middle119_upper, middle120_upper] <;> decide +kernel


end OddZetaFour.G46.Certificate
