import OddZetaFour.G46.Analysis.ContourKernel

/-! The half-integer contour line and its holomorphic integrand. -/
noncomputable section
namespace OddZetaFour.G46.Analysis
open Complex OddZetaSix
/-- Half-integer vertical contour abscissa at minus the G46 anchor minus one half. -/
def contourAbscissa (n : ℕ) : ℝ := -(anchor n : ℝ) - 1 / 2

/-- Point on the vertical contour at height `y`. -/
def contourPoint (n : ℕ) (y : ℝ) : ℂ :=
  (contourAbscissa n : ℂ) + (y : ℂ) * Complex.I

@[simp] theorem contourPoint_re (n : ℕ) (y : ℝ) :
    (contourPoint n y).re = contourAbscissa n := by
  simp [contourPoint]

@[simp] theorem contourPoint_im (n : ℕ) (y : ℝ) :
    (contourPoint n y).im = y := by
  simp [contourPoint]

theorem contourAbscissa_in_halfplane (n : ℕ) :
    -(18*(n : ℝ)+1)<contourAbscissa n := by
  have h : (anchor n : ℝ) ≤ (n : ℝ) := by exact_mod_cast anchor_le n
  unfold contourAbscissa
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem contourAbscissa_ne_int (n : ℕ) (m : ℤ) :
    contourAbscissa n ≠ (m : ℝ) := OddZetaSix.sixContourAbscissa_ne_int (anchor n) m

theorem contourPoint_eq_upstream (n : ℕ) (y : ℝ) :
    contourPoint n y = OddZetaSix.sixContourPoint (anchor n) y := rfl

def contourIntegrand (n i j : ℕ) (z : ℂ) : ℂ :=
  entryComplex n i j z * sixContourKernel z

theorem contourIntegrand_analyticAt (n i j : ℕ) (z : ℂ)
    (hz : -(18*(n : ℝ)+1)<z.re) (h : Complex.sin ((Real.pi : ℂ)*z) ≠ 0) :
    AnalyticAt ℂ (contourIntegrand n i j) z :=
  (entryComplex_analyticAt n i j z hz).mul (sixContourKernel_analyticAt z h)

end OddZetaFour.G46.Analysis
