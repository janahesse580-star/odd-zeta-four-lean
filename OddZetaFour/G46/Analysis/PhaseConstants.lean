import OddZetaFour.G46.Certificate.Analytic.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The factorial contribution excluded from the frozen contour field. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic (Block phaseBlocks)

def blockWidth (b : Block) : ℝ := ((b.right-b.left : ℚ) : ℝ)

def blockFactorialTerm (b : Block) : ℝ :=
  -(b.weight : ℝ) * (blockWidth b * (Real.log (blockWidth b)-1))

def blockFactorialConstant : ℝ := (phaseBlocks.map blockFactorialTerm).sum

end OddZetaFour.G46.Analysis

