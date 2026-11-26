/- Generated from the frozen G46 certificate by g46/generate_arithmetic_aggregate.py. -/
import OddZetaFour.G46.Certificate.Generated.ArithmeticSmall000
import OddZetaFour.G46.Certificate.Generated.ArithmeticSmall001
import OddZetaFour.G46.Certificate.Generated.ArithmeticSmall002
import OddZetaFour.G46.Certificate.Generated.ArithmeticSmall003
import OddZetaFour.G46.Certificate.Generated.ArithmeticSmall004
import OddZetaFour.G46.Certificate.Generated.ArithmeticMiddle000
import OddZetaFour.G46.Certificate.Generated.ArithmeticMiddle001
import OddZetaFour.G46.Certificate.Generated.ArithmeticMiddle002
import OddZetaFour.G46.Certificate.Generated.ArithmeticMiddle003
import OddZetaFour.G46.Certificate.Generated.ArithmeticMiddle004
import OddZetaFour.G46.Certificate.Generated.ArithmeticMiddle005
import OddZetaFour.G46.Certificate.Generated.ArithmeticMiddle006
import OddZetaFour.G46.Certificate.Generated.ArithmeticMiddle007
import OddZetaFour.G46.Certificate.Generated.ArithmeticTail

namespace OddZetaFour.G46.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def smallBandRows : List SmallRow := [smallGroup000, smallGroup001, smallGroup002, smallGroup003, smallGroup004].flatten

theorem smallBandRows_checked : smallBandRows.all checkSmallRow = true := by
  simp only [smallBandRows, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append, smallGroup000_checked,
    smallGroup001_checked, smallGroup002_checked, smallGroup003_checked, smallGroup004_checked, Bool.and_true]

theorem smallBandRows_chain :
    checkBandChain SmallRow.a SmallRow.b ⟨1, 1⟩ ⟨0, 1⟩ smallBandRows = true := by
  simpa only [smallBandRows, List.flatten_cons, List.flatten_nil, List.append_nil] using
    (checkBandChain_append smallGroup000_chain (checkBandChain_append smallGroup001_chain (checkBandChain_append smallGroup002_chain (checkBandChain_append smallGroup003_chain (smallGroup004_chain)))))

theorem smallBandRows_upper : smallUnits smallBandRows = 49910587978413534 := by
  simp only [smallBandRows, List.flatten_cons, List.flatten_nil, List.append_nil, smallUnits_append, smallGroup000_upper,
    smallGroup001_upper, smallGroup002_upper, smallGroup003_upper, smallGroup004_upper] <;> decide +kernel

def middleBandRows : List MiddleRow := [middleGroup000, middleGroup001, middleGroup002, middleGroup003, middleGroup004, middleGroup005, middleGroup006, middleGroup007].flatten

theorem middleBandRows_checked : checkFastMiddle middleBandRows = true := by
  simp only [middleBandRows, List.flatten_cons, List.flatten_nil, List.append_nil, checkFastMiddle_append, middleGroup000_checked,
    middleGroup001_checked, middleGroup002_checked, middleGroup003_checked, middleGroup004_checked, middleGroup005_checked, middleGroup006_checked,
    middleGroup007_checked, Bool.and_true]

theorem middleBandRows_chain :
    checkBandChain middleLeft middleRight ⟨25, 1⟩ ⟨11, 20⟩ middleBandRows = true := by
  simpa only [middleBandRows, List.flatten_cons, List.flatten_nil, List.append_nil] using
    (checkBandChain_append middleGroup000_chain (checkBandChain_append middleGroup001_chain (checkBandChain_append middleGroup002_chain (checkBandChain_append middleGroup003_chain (checkBandChain_append middleGroup004_chain (checkBandChain_append middleGroup005_chain (checkBandChain_append middleGroup006_chain (middleGroup007_chain))))))))

theorem middleBandRows_upper : upperSum middleUpper middleBandRows = upperRat (6056391877322561461674984659011731995732641371262978997696613113052799236632971850562369525777147957019809281419144454891341226878062878867695218446827657457) 3000730017111909773961369288620945008298217886029222933540123718761158366815165995330937368364732425147865902316447990630228058054345236110788100435609600000 := by
  simp only [middleBandRows, List.flatten_cons, List.flatten_nil, List.append_nil, upperSum_append, middleGroup000_upper,
    middleGroup001_upper, middleGroup002_upper, middleGroup003_upper, middleGroup004_upper, middleGroup005_upper, middleGroup006_upper,
    middleGroup007_upper] <;> decide +kernel

theorem arithmeticRowsChecked :
    smallBandRows.all checkSmallRow = true ∧ checkFastMiddle middleBandRows = true ∧
    shortRows.all checkShortRow = true ∧ highRows.all checkHighRow = true ∧
    factorialTailRows.all checkFactorialTail = true :=
  ⟨smallBandRows_checked, middleBandRows_checked, shortWindow_checked,
   highTail_checked.1, highTail_checked.2⟩

theorem arithmeticBandsCovered :
    checkBandChain SmallRow.a SmallRow.b ⟨1, 1⟩ ⟨0, 1⟩ smallBandRows = true ∧
    checkBandChain middleLeft middleRight ⟨25, 1⟩ ⟨11, 20⟩ middleBandRows = true ∧
    checkBandChain ShortRow.a ShortRow.b ⟨31, 1⟩ ⟨25, 1⟩ shortBelow31 = true ∧
    checkBandChain ShortRow.a ShortRow.b ⟨46, 1⟩ ⟨31, 1⟩ shortAbove31 = true ∧
    checkBandChain HighRow.a HighRow.b ⟨54, 1⟩ ⟨46, 1⟩ highRows = true ∧
    factorialTailRows.map FactorialTailRow.k = [1, 2, 3] :=
  ⟨smallBandRows_chain, middleBandRows_chain, shortBelow31_chain,
   shortAbove31_chain, highRows_chain, factorialTail_layers⟩

def arithmeticBudget : Rat :=
  upperRat (smallUnits smallBandRows) (10^18) + upperSum middleUpper middleBandRows +
    upperSum shortUpper shortBelow31 + upperSum shortUpper shortAbove31 +
    upperSum highUpper highRows + upperSum factorialUpper factorialTailRows

theorem arithmeticBudget_exact : arithmeticBudget = upperRat (177245537965112113089397816193021598696193423413470523831714735019196146117697705110441167880889409399782534255025500853462090846481494765815549162597143839533075470511) 29304004073358493886341496959188916096662284043254130210352770691026937175929355423153685237936840089334627952309062408498320879436965196394415043316500000000000000000 := by
  rw [arithmeticBudget, smallBandRows_upper, middleBandRows_upper,
    shortBelow31_upper, shortAbove31_upper, highRows_upper, factorialTailRows_upper] <;> decide +kernel

theorem arithmeticBudget_le : arithmeticBudget ≤ upperRat 6050 1000 := by
  rw [arithmeticBudget_exact] <;> decide +kernel

end OddZetaFour.G46.Certificate
