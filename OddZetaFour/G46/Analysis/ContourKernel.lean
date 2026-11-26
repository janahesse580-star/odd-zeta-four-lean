import OddZetaFour.G46.Identity.Protection
import OddZetaFour.G46.Analysis.KernelValue
import OddZetaSix.B40a.Analysis.ComplexKernel
import Batteries.Tactic.OpenPrivate

/-! The complex G46 entry and its residue series. The generic complex derivative
and partial fraction argument follow the MIT-licensed B40a development. -/
noncomputable section
set_option autoImplicit false
namespace OddZetaFour.G46.Analysis
open Polynomial Finset Filter MeasureTheory Set Complex OddZetaSix
open scoped BigOperators Topology Interval

open private aeval_complex_ofReal complex_fourthDerivative_const_div_pow_add
  complex_contDiffAt_const_div_pow_add from OddZetaSix.B40a.Analysis.ComplexKernel

/-- Half-integer anchor for the frozen first centered real coordinate. -/
def anchor (n : ℕ) : ℕ := 17249*n/125000000

theorem anchor_le (n : ℕ) : anchor n ≤ n := by
  unfold anchor
  apply Nat.div_le_of_le_mul
  omega

theorem anchor_protected (n : ℕ) : anchor n ≤ 10*n := (anchor_le n).trans (by omega)

/-- Complex evaluation of `R_n(z) E_i(z + c_n) E_j(z + c_n)`. -/
def entryComplex (n i j : ℕ) (z : ℂ) : ℂ :=
  aeval z (C (kernelNormalization n) * kernelNumerator n * kernelCenteredMultiplier n i j) /
    aeval z (kernelDenominator n)

/-- Open pole-free half-plane `{z : ℂ | -(18 n + 1) < Re z}`. -/
def complexHalfPlane (n : ℕ) : Set ℂ :=
  {z | -(18 * (n : ℝ) + 1) < z.re}

theorem isOpen_complexHalfPlane (n : ℕ) : IsOpen (complexHalfPlane n) :=
  isOpen_lt continuous_const Complex.continuous_re

theorem six_pole_translate_complex_ne_zero (n k : ℕ) (hk : k ∈ kernelPoleSet n)
    (z : ℂ) (hz : -(18 * (n : ℝ) + 1) < z.re) : z + (k : ℂ) ≠ 0 := by
  have hp : 0 < (z + (k : ℂ)).re := by
    simpa using kernel_pole_translate_pos n k hk z.re hz
  intro h
  simp [h] at hp

theorem six_denominator_complex_eval_ne_zero (n : ℕ) (z : ℂ)
    (hz : -(18 * (n : ℝ) + 1) < z.re) : aeval z (kernelDenominator n) ≠ 0 := by
  rw [kernel_denominator_powers]
  simp only [map_prod, map_pow, map_add, aeval_X, map_natCast]
  exact Finset.prod_ne_zero_iff.mpr fun k hk =>
    pow_ne_zero _ (six_pole_translate_complex_ne_zero n k hk z hz)

theorem entryComplex_analyticAt (n i j : ℕ) (z : ℂ)
    (hz : -(18 * (n : ℝ) + 1) < z.re) : AnalyticAt ℂ (entryComplex n i j) z :=
  (analyticAt_id.aeval_polynomial
    (C (kernelNormalization n) * kernelNumerator n * kernelCenteredMultiplier n i j)).div
    (analyticAt_id.aeval_polynomial (kernelDenominator n))
    (six_denominator_complex_eval_ne_zero n z hz)

theorem entryComplex_ofReal (n i j : ℕ) (x : ℝ) :
    entryComplex n i j (x : ℂ) = (kernelEntryReal n i j x : ℂ) := by
  simp only [entryComplex, kernelEntryReal, aeval_complex_ofReal, Complex.ofReal_div]

theorem kernelPoleComplement_complex_eval (n k l : ℕ) (hk : k ∈ kernelPoleSet n)
    (hl : l < kernelPoleOrder n k) (z : ℂ) (hz : -(18 * (n : ℝ) + 1) < z.re) :
    aeval z (kernelPoleComplement n k l) =
      aeval z (kernelDenominator n) / (z + (k : ℂ)) ^ (l + 1) := by
  have h := congrArg (fun P : ℚ[X] => aeval z P) (kernelPoleComplement_mul n k l hk hl)
  simp only [map_mul, map_pow, map_add, aeval_X, map_natCast] at h
  exact (eq_div_iff (pow_ne_zero _ (six_pole_translate_complex_ne_zero n k hk z hz))).mpr
    (by simpa only [mul_comm] using h)

theorem entryComplex_partial_fractions (n : ℕ) (i j : Fin (fourRank n))
    (z : ℂ) (hz : -(18 * (n : ℝ) + 1) < z.re) :
    entryComplex n i j z = ∑ k ∈ kernelPoleSet n, ∑ l,
      (kernelPrincipalCoefficients n i j k l : ℂ) / (z + (k : ℂ)) ^ (l.val + 1) := by
  unfold entryComplex
  rw [kernel_cleared_partial_fractions]
  simp only [map_sum, map_mul, aeval_C, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l _
  rw [kernelPoleComplement_complex_eval n k l.val hk l.isLt z hz]
  have hd := six_denominator_complex_eval_ne_zero n z hz
  have hp := pow_ne_zero (l.val + 1) (six_pole_translate_complex_ne_zero n k hk z hz)
  field_simp
  simp

theorem entryComplex_eventuallyEq_partial_fractions (n : ℕ) (i j : Fin (fourRank n))
    (z : ℂ) (hz : -(18 * (n : ℝ) + 1) < z.re) :
    entryComplex n i j =ᶠ[𝓝 z]
      (fun w : ℂ => ∑ k ∈ kernelPoleSet n, ∑ l : Fin (kernelPoleOrder n k),
        (kernelPrincipalCoefficients n i j k l : ℂ) / (w + (k : ℂ)) ^ (l.val + 1)) := by
  filter_upwards [(isOpen_complexHalfPlane n).mem_nhds hz] with w hw
  exact entryComplex_partial_fractions n i j w hw

theorem entryComplex_fourthDerivative (n : ℕ) (i j : Fin (fourRank n))
    (z : ℂ) (hz : -(18 * (n : ℝ) + 1) < z.re) :
    iteratedDeriv 4 (entryComplex n i j) z / 24 =
      ∑ k ∈ kernelPoleSet n, ∑ l : Fin (kernelPoleOrder n k),
        (kernelPrincipalCoefficients n i j k l : ℂ) * ((l.val + 4).choose 4 : ℂ) /
          (z + (k : ℂ)) ^ (l.val + 5) := by
  have hsmooth (k : ℕ) (hk : k ∈ kernelPoleSet n) :
      ContDiffAt ℂ 4 (fun w : ℂ => ∑ l : Fin (kernelPoleOrder n k),
        (kernelPrincipalCoefficients n i j k l : ℂ) / (w + (k : ℂ)) ^ (l.val + 1)) z := by
    apply ContDiffAt.sum
    intro l _
    exact complex_contDiffAt_const_div_pow_add 4 (l.val + 1)
      (kernelPrincipalCoefficients n i j k l : ℂ) z (k : ℂ)
      (six_pole_translate_complex_ne_zero n k hk z hz)
  rw [Filter.EventuallyEq.iteratedDeriv_eq 4
    (entryComplex_eventuallyEq_partial_fractions n i j z hz)]
  rw [iteratedDeriv_fun_sum hsmooth, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDeriv_fun_sum (fun l _ =>
    complex_contDiffAt_const_div_pow_add 4 (l.val + 1)
      (kernelPrincipalCoefficients n i j k l : ℂ) z (k : ℂ)
      (six_pole_translate_complex_ne_zero n k hk z hz)), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  simpa only [Nat.add_assoc, Nat.reduceAdd] using
    complex_fourthDerivative_const_div_pow_add (l.val + 1) (by omega)
      (kernelPrincipalCoefficients n i j k l : ℂ) z (k : ℂ)
      (six_pole_translate_complex_ne_zero n k hk z hz)

theorem entryComplex_dividedFourthDerivative_ofReal (n : ℕ) (i j : Fin (fourRank n))
    (x : ℝ) (hx : -(18 * (n : ℝ) + 1) < x) :
    iteratedDeriv 4 (entryComplex n i j) (x : ℂ) / 24 =
      ((iteratedDeriv 4 (kernelEntryReal n i j) x / 24 : ℝ) : ℂ) := by
  rw [entryComplex_fourthDerivative n i j (x : ℂ) (by simpa using hx),
    kernelEntryReal_fourthDerivative n i j x hx]
  push_cast
  rfl

/-- The fourth derivative vanishes at the protected negative integers. -/
theorem entryComplex_dividedFourthDerivative_protected (n : ℕ) (i j : Fin (fourRank n))
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ 10*n) :
    iteratedDeriv 4 (entryComplex n i j) (-(k : ℂ)) / 24 = 0 := by
  have hx : -(18 * (n : ℝ) + 1) < -(k : ℝ) := by
    have h : (k : ℝ) ≤ 10*(n : ℝ) := by exact_mod_cast hkn
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
    entryComplex_dividedFourthDerivative_ofReal n i j _ hx, kernelEntryReal_eq,
    protected_entry_derivatives n i j k 4 hk hkn (by decide)]
  simp

/-- Removing the protected negative integer terms to the left of the anchor. -/
theorem hasSum_contour_residue_series (n : ℕ) (i j : Fin (fourRank n)) :
    HasSum (fun v : ℕ => iteratedDeriv 4 (entryComplex n i j) ((v : ℂ) - (anchor n : ℂ)) / 24)
      (fourFunctional n i j : ℂ) := by
  have horig : HasSum (fun v : ℕ =>
      iteratedDeriv 4 (entryComplex n i j) ((v : ℂ) - 10*(n : ℂ)) / 24)
      (kernelFunctional n i j : ℂ) := by
    have hreal : HasSum (fun v : ℕ =>
        iteratedDeriv 4 (kernelEntryReal n i j) ((v : ℝ) - 10*(n : ℝ)) / 24)
        (kernelFunctional n i j) := (summable_kernel_fourthDerivative n i j).hasSum
    apply (Complex.hasSum_ofReal.mpr hreal).congr_fun
    intro v
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_ofNat] using
      entryComplex_dividedFourthDerivative_ofReal n i j
        ((v : ℝ)-10*(n : ℝ)) (kernel_summation_point_in_halfline n v)
  let N := 10*n-anchor n
  have hN : N+anchor n=10*n := Nat.sub_add_cancel (anchor_protected n)
  have hshift := (hasSum_nat_add_iff' N (f := fun v : ℕ =>
      iteratedDeriv 4 (entryComplex n i j) ((v : ℂ)-10*(n : ℂ)) / 24)).mpr horig
  have hzero : (∑ v ∈ range N,
      iteratedDeriv 4 (entryComplex n i j) ((v : ℂ)-10*(n : ℂ)) / 24) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have hv' := mem_range.mp hv
    have hx : (v : ℂ)-10*(n : ℂ) = -((10*n-v : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : v ≤ 10*n)]; push_cast; ring
    rw [hx]
    exact entryComplex_dividedFourthDerivative_protected n i j (10*n-v) (by omega) (by omega)
  rw [hzero,sub_zero,← fourFunctional_eq_kernel] at hshift
  refine hshift.congr_fun ?_
  intro v
  have hC : (N : ℂ)+(anchor n : ℂ)=10*(n : ℂ) := by exact_mod_cast hN
  have hz : ((v+N : ℕ) : ℂ)-10*(n : ℂ) = (v : ℂ)-(anchor n : ℂ) := by
    push_cast
    linear_combination hC
  rw [hz]

end OddZetaFour.G46.Analysis
