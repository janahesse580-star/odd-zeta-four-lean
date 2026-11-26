import OddZetaFour.G46.Model

noncomputable section
namespace OddZetaFour.G46.Analysis
open Polynomial

/-- The unscaled G46 scalar kernel, without the two basis factors. -/
def staircaseKernel (n : ℕ) (z : ℂ) : ℂ :=
  (normalization n : ℂ) * aeval z (numerator n) / aeval z (denominator n)

end OddZetaFour.G46.Analysis
