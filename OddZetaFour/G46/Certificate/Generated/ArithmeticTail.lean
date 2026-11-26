/- Generated from the frozen G46 certificate by g46/generate_arithmetic_aggregate.py. -/
import OddZetaFour.G46.Certificate.ArithmeticSummary
import OddZetaFour.G46.Certificate.Generated.ShortWindow
import OddZetaFour.G46.Certificate.Generated.HighTail

namespace OddZetaFour.G46.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def shortBelow31 : List ShortRow := shortRows.take 18

def shortAbove31 : List ShortRow := shortRows.drop 18

theorem shortBelow31_chain :
    checkBandChain ShortRow.a ShortRow.b ⟨31, 1⟩ ⟨25, 1⟩ shortBelow31 = true := by
  decide +kernel

theorem shortBelow31_upper : upperSum shortUpper shortBelow31 = upperRat (1097) 1840 := by
  decide +kernel

theorem shortAbove31_chain :
    checkBandChain ShortRow.a ShortRow.b ⟨46, 1⟩ ⟨31, 1⟩ shortAbove31 = true := by
  decide +kernel

theorem shortAbove31_upper : upperSum shortUpper shortAbove31 = upperRat (41353) 25760 := by
  decide +kernel

theorem highRows_chain :
    checkBandChain HighRow.a HighRow.b ⟨54, 1⟩ ⟨46, 1⟩ highRows = true := by
  decide +kernel

theorem highRows_upper : upperSum highUpper highRows = upperRat (733) 3220 := by
  decide +kernel

theorem factorialTail_layers : factorialTailRows.map FactorialTailRow.k = [1, 2, 3] := by
  decide +kernel

theorem factorialTail_intervals :
    factorialTailRows.map (fun r => (upperRat 46 1, upperRat 140 r.k)) =
      [(upperRat 46 1, upperRat 140 1), (upperRat 46 1, upperRat 70 1),
       (upperRat 46 1, upperRat 140 3)] := by
  decide +kernel

theorem factorialTailRows_upper : upperSum factorialUpper factorialTailRows = upperRat (3746) 2415 := by
  decide +kernel


end OddZetaFour.G46.Certificate
