/- Generated from g46/certificate.json by g46/generate.py. -/
import OddZetaFour.G46.Certificate.Arithmetic

namespace OddZetaFour.G46.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def highRows : List HighRow := [
  ⟨⟨46, 1⟩, ⟨140, 3⟩, 661, 14490⟩,
  ⟨⟨140, 3⟩, ⟨47, 1⟩, 1181, 57960⟩,
  ⟨⟨47, 1⟩, ⟨48, 1⟩, 6, 115⟩,
  ⟨⟨48, 1⟩, ⟨49, 1⟩, 257, 6440⟩,
  ⟨⟨49, 1⟩, ⟨50, 1⟩, 47, 1610⟩,
  ⟨⟨50, 1⟩, ⟨51, 1⟩, 129, 6440⟩,
  ⟨⟨51, 1⟩, ⟨52, 1⟩, 79, 6440⟩,
  ⟨⟨52, 1⟩, ⟨53, 1⟩, 1, 161⟩,
  ⟨⟨53, 1⟩, ⟨54, 1⟩, 3, 1610⟩
]

def factorialTailRows : List FactorialTailRow := [
  ⟨1, 2209, 1610⟩,
  ⟨2, 144, 805⟩,
  ⟨3, 1, 4830⟩
]

theorem highTail_checked : highRows.all checkHighRow = true ∧
    factorialTailRows.all checkFactorialTail = true := by
  decide +kernel

end OddZetaFour.G46.Certificate
