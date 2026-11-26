import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Weaken a lower curvature estimate by adding a nonnegative square. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Set

theorem quadraticConvex_weaken {f : ℝ → ℝ} {a b : ℝ}
    (h : ConvexOn ℝ (Icc 0 1) (fun t => f t-b*t^2/2)) (hab : a≤b) :
    ConvexOn ℝ (Icc 0 1) (fun t=>f t-a*t^2/2) := by
  have hq : ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => t^2) :=
    (((show Even 2 by decide).convexOn_pow (𝕜:=ℝ)).subset (subset_univ _) (convex_Icc _ _))
  have hs : 0 ≤ (b-a)/2 := div_nonneg (sub_nonneg.mpr hab) (by norm_num)
  apply (h.add (hq.smul hs)).congr
  intro t _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end OddZetaFour.G46.Analysis
