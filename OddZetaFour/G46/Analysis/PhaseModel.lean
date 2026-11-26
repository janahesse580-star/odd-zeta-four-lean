import OddZetaFour.G46.Certificate.Analytic.Geometry
import OddZetaSix.B40a.Analysis.PhaseEndpoints

/-! The continuous staircase field uses the horizontal logarithmic primitive
at the 34 signed endpoints of the frozen blocks. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OddZetaFour.G46.Analysis

open OddZetaSix.B40a.Cert (primReal)
open Certificate.Analytic (Block phaseBlocks)

def phaseReal (x y : ℝ) : ℝ :=
  -2*y*Real.pi + (phaseBlocks.map fun (b : Block) =>
    (b.weight : ℝ) * (primReal (x+b.right) y - primReal (x+b.left) y)).sum

def phase (z : ℂ) : ℝ := phaseReal z.re |z.im|

theorem phase_of_im_nonneg (z : ℂ) (hz : 0 ≤ z.im) :
    phase z = phaseReal z.re z.im := by
  rw [phase, abs_of_nonneg hz]

theorem phase_conj (z : ℂ) : phase (star z) = phase z := by
  simp [phase, Complex.conj_re, Complex.conj_im]

end OddZetaFour.G46.Analysis

