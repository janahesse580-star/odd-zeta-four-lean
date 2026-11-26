import OddZetaFour.G46.Analysis.StaircasePhase
import OddZetaFour.G46.Analysis.TrigDecay

/-! Multiplication by the cotangent derivative contributes the vertical term of the phase. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open OddZetaSix

theorem staircaseKernel_trig_bound {n : ℕ} (hn : 0 < n) {z : ℂ} {x y θ η : ℝ}
    (hx : 11/20 ≤ x) (hy : 0 ≤ y) (hη : 0 < η)
    (hreal : z.re+1=staircaseScale n*(x-41/46+θ))
    (him : |z.im|=staircaseScale n*y) (hθ : |θ|≤2/staircaseScale n)
    (k : ℤ) (hc : |z.re-((k:ℝ)+1/2)|≤20*|z.im|) :
    ‖staircaseKernel n z*sixContourKernel z‖ ≤ 2*trigDecayConstant*‖z+(center n : ℂ)‖ *
      Real.exp (staircaseScale n*(phaseReal x y+blockFactorialConstant) +
        staircaseBlockError (staircaseScale n) η) := by
  rw [norm_mul]
  apply (mul_le_mul (staircaseKernel_phase_bound hn hx hy hη hreal him hθ)
    (halfInteger_trig_decay k z hc) (norm_nonneg _) (by positivity)).trans_eq
  rw [him]
  rw [show (2*‖z+(center n : ℂ)‖*Real.exp
      (staircaseScale n*(phaseReal x y+blockFactorialConstant+2*y*Real.pi)+
        staircaseBlockError (staircaseScale n) η)) *
        (trigDecayConstant*Real.exp (-2*Real.pi*(staircaseScale n*y))) =
      2*trigDecayConstant*‖z+(center n : ℂ)‖ *
      (Real.exp (staircaseScale n*(phaseReal x y+blockFactorialConstant+2*y*Real.pi)+
        staircaseBlockError (staircaseScale n) η) *
        Real.exp (-2*Real.pi*(staircaseScale n*y))) by ring]
  rw [←Real.exp_add]
  congr 2
  ring

end OddZetaFour.G46.Analysis

