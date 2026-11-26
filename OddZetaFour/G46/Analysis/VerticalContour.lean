import OddZetaFour.G46.Analysis.ContourLine
import OddZetaSix.B40a.Analysis.Vertical
import Batteries.Tactic.OpenPrivate

/-! The upward half-integer contour with the entrywise G46 residue identity.
The generic rectangle and coefficient norm results are reused from the
MIT-licensed B40a development. -/
noncomputable section
set_option autoImplicit false
namespace OddZetaFour.G46.Analysis
open Polynomial Finset Filter MeasureTheory Set Complex OddZetaSix
open scoped BigOperators Topology Interval

open OddZetaSix.B40a (polynomialCoefficientNorm)
open private norm_aeval_le_coefficientNorm sixRectBoundary sixRectBoundary_eq_zero_of_analytic
  sixPolePrincipal sixPolePrincipal_exact SixRectIntegrable sixRectIntegrable_of_edges
  sixRectBoundary_add sixRectIntegrable_principal sixRectBoundary_principal
  SixRectIntegrable.mk SixRectIntegrable.bottom SixRectIntegrable.top
  SixRectIntegrable.right SixRectIntegrable.left finite_principal_removal from OddZetaSix.B40a.Analysis.Vertical

def entryCoefficientNorm (n i j : ℕ) : ℝ :=
  polynomialCoefficientNorm
    (C (kernelNormalization n) * kernelNumerator n * kernelCenteredMultiplier n i j)

def contourDecayRadius (n : ℕ) : ℝ := 2 * (64 * (n : ℝ) + 1)

def contourDecayConstant (n : ℕ) : ℝ :=
  2 ^ (406 * n + 10) *
    (1 + ∑ i : Fin (fourRank n), ∑ j : Fin (fourRank n), entryCoefficientNorm n i j)

theorem contourDecayRadius_ge_two (n : ℕ) : 2 ≤ contourDecayRadius n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  dsimp [contourDecayRadius]; linarith

private theorem entryCoefficientNorm_nonneg (n i j : ℕ) :
    0 ≤ entryCoefficientNorm n i j := by
  unfold entryCoefficientNorm polynomialCoefficientNorm
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem contourDecayConstant_pos (n : ℕ) : 0 < contourDecayConstant n := by
  unfold contourDecayConstant
  apply mul_pos (by positivity)
  have h : 0 ≤ ∑ i : Fin (fourRank n), ∑ j : Fin (fourRank n), entryCoefficientNorm n i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      entryCoefficientNorm_nonneg n i j
  linarith

private theorem six_sum_pole_orders (n : ℕ) :
    (∑ k ∈ kernelPoleSet n, kernelPoleOrder n k) = 406 * n + 10 := by
  have h := congrArg Polynomial.natDegree (kernel_denominator_powers n)
  rw [kernelDenominator_degree,
    natDegree_prod_of_monic _ _ (fun (k : ℕ) _ =>
      (monic_X_add_C (k : ℚ)).pow (kernelPoleOrder n k))] at h
  simpa only [natDegree_pow, natDegree_X_add_C, mul_one] using h.symm

private theorem six_denominator_norm_lower (n : ℕ) (z : ℂ)
    (hz : contourDecayRadius n ≤ ‖z‖) :
    (‖z‖ / 2) ^ (406 * n + 10) ≤ ‖aeval z (kernelDenominator n)‖ := by
  rw [kernel_denominator_powers]
  simp only [map_prod, map_pow, map_add, aeval_X, map_natCast, norm_prod, norm_pow]
  rw [← six_sum_pole_orders n, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (by positivity) _)
  intro k hk
  apply pow_le_pow_left₀ (by positivity)
  have hk' : (k : ℝ) ≤ 64 * (n : ℝ) + 1 := by exact_mod_cast (kernel_pole_address_bounds n k hk).2
  have ht : ‖z‖ ≤ ‖z + (k : ℂ)‖ + (k : ℝ) := by
    simpa only [add_sub_cancel_right, Complex.norm_natCast] using norm_sub_le (z + (k : ℂ)) k
  dsimp [contourDecayRadius] at hz
  linarith

private theorem six_entry_numerator_degree_decay (n : ℕ) (i j : Fin (fourRank n)) :
    (C (kernelNormalization n) * kernelNumerator n * kernelCenteredMultiplier n i j).natDegree +
      (13) ≤ 406 * n + 10 := by
  rw [natDegree_mul
    (mul_ne_zero (by simpa using kernelNormalization_ne_zero n) (kernelNumerator_monic n).ne_zero)
    (centeredMultiplier_ne_zero n i j), natDegree_C_mul (kernelNormalization_ne_zero n),
    kernelNumerator_degree, centeredMultiplier_degree]
  have hi : i.val < 70 * n := i.isLt
  have hj : j.val < 70 * n := j.isLt
  omega

theorem entryComplex_norm_le_decay (n : ℕ) (i j : Fin (fourRank n)) (z : ℂ)
    (hz : contourDecayRadius n ≤ ‖z‖) :
    ‖entryComplex n i j z‖ ≤ contourDecayConstant n / ‖z‖ ^ (13) := by
  let P := C (kernelNormalization n) * kernelNumerator n * kernelCenteredMultiplier n i j
  let A := entryCoefficientNorm n i j
  have hx : 1 ≤ ‖z‖ := le_trans (by norm_num : (1 : ℝ) ≤ 2)
    ((contourDecayRadius_ge_two n).trans hz)
  have hxpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hx
  have hA : 0 ≤ A := entryCoefficientNorm_nonneg n i j
  have hN : ‖aeval z P‖ ≤ A * ‖z‖ ^ P.natDegree := norm_aeval_le_coefficientNorm P z hx
  have hd := six_entry_numerator_degree_decay n i j
  have hDlow := six_denominator_norm_lower n z hz
  have hDpos : 0 < ‖aeval z (kernelDenominator n)‖ :=
    lt_of_lt_of_le (pow_pos (by positivity) _) hDlow
  have hAtot : A ≤ 1 + ∑ a : Fin (fourRank n), ∑ b : Fin (fourRank n), entryCoefficientNorm n a b := by
    have h1 : A ≤ ∑ b : Fin (fourRank n), entryCoefficientNorm n i b :=
      Finset.single_le_sum (f := fun b : Fin (fourRank n) => entryCoefficientNorm n i b)
        (fun b _ => entryCoefficientNorm_nonneg n i b) (Finset.mem_univ j)
    have h2 : (∑ b : Fin (fourRank n), entryCoefficientNorm n i b) ≤
        ∑ a : Fin (fourRank n), ∑ b : Fin (fourRank n), entryCoefficientNorm n a b :=
      Finset.single_le_sum
        (f := fun a : Fin (fourRank n) => ∑ b : Fin (fourRank n), entryCoefficientNorm n a b)
        (fun a _ => Finset.sum_nonneg fun b _ => entryCoefficientNorm_nonneg n a b) (Finset.mem_univ i)
    linarith
  rw [entryComplex, norm_div]
  apply (div_le_div_iff₀ hDpos (pow_pos hxpos _)).mpr
  change ‖aeval z P‖ * ‖z‖ ^ (13) ≤ _
  calc
    _ ≤ (A * ‖z‖ ^ P.natDegree) * ‖z‖ ^ (13) :=
      mul_le_mul_of_nonneg_right hN (pow_nonneg (norm_nonneg _) _)
    _ = A * ‖z‖ ^ (P.natDegree + (13)) := by rw [pow_add]; ring
    _ ≤ A * ‖z‖ ^ (406 * n + 10) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hd) hA
    _ = (2 ^ (406 * n + 10) * A) * (‖z‖ / 2) ^ (406 * n + 10) := by rw [div_pow]; field_simp
    _ ≤ contourDecayConstant n * (‖z‖ / 2) ^ (406 * n + 10) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAtot (by positivity))
        (pow_nonneg (by positivity) _)
    _ ≤ contourDecayConstant n * ‖aeval z (kernelDenominator n)‖ :=
      mul_le_mul_of_nonneg_left hDlow (contourDecayConstant_pos n).le

def contourIntegrandDecayConstant (n : ℕ) : ℝ :=
  4 * Real.pi ^ 5 * contourDecayConstant n

theorem contourIntegrandDecayConstant_pos (n : ℕ) :
    0 < contourIntegrandDecayConstant n :=
  mul_pos (by positivity) (contourDecayConstant_pos n)

theorem contourIntegrand_norm_le_decay (n : ℕ) (i j : Fin (fourRank n)) (z : ℂ)
    (hz : contourDecayRadius n ≤ ‖z‖)
    (hs : 1 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖) :
    ‖contourIntegrand n i j z‖ ≤
      contourIntegrandDecayConstant n / ‖z‖ ^ (13) := by
  rw [contourIntegrand, norm_mul]
  calc
    _ ≤ (contourDecayConstant n / ‖z‖ ^ (13)) * (4 * Real.pi ^ 5) :=
      mul_le_mul (entryComplex_norm_le_decay n i j z hz)
        (sixContourKernel_norm_le z hs) (norm_nonneg _)
        (div_nonneg (contourDecayConstant_pos n).le (pow_nonneg (norm_nonneg _) _))
    _ = _ := by unfold contourIntegrandDecayConstant; ring

/-- Upward-oriented vertical contour integrand on `Re z = -n - 1/2`. -/
def verticalIntegrand (n i j : ℕ) (y : ℝ) : ℂ :=
  contourIntegrand n i j (contourPoint n y) * Complex.I

theorem verticalIntegrand_continuous (n i j : ℕ) :
    Continuous (verticalIntegrand n i j) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have ha := contourIntegrand_analyticAt n i j (contourPoint n y)
    (by simpa using contourAbscissa_in_halfplane n) (six_sin_ne_zero_on_contour (anchor n) y)
  exact (ha.continuousAt.comp (by unfold contourPoint; fun_prop)).mul continuousAt_const

theorem verticalIntegrand_integrable (n : ℕ) (i j : Fin (fourRank n)) :
    Integrable (verticalIntegrand n i j) := by
  let g : ℝ → ℝ := fun y => (1 + y ^ 2)⁻¹
  have hbound : ∀ y : ℝ, contourDecayRadius n ≤ |y| →
      ‖verticalIntegrand n i j y‖ ≤ (2 * contourIntegrandDecayConstant n) * ‖g y‖ := by
    intro y hy
    have hy1 : 1 ≤ |y| := (by norm_num : (1 : ℝ) ≤ 2).trans ((contourDecayRadius_ge_two n).trans hy)
    have hr : |y| ≤ ‖contourPoint n y‖ := by
      simpa [contourPoint] using Complex.abs_im_le_norm (contourPoint n y)
    have hs : 1 ≤ ‖Complex.sin ((Real.pi : ℂ) * contourPoint n y)‖ := by
      apply six_sin_norm_ge_one_half_integer (-(anchor n : ℤ) - 1)
      simp only [contourPoint_re, contourAbscissa]; push_cast; ring
    have hdec : ‖verticalIntegrand n i j y‖ ≤
        contourIntegrandDecayConstant n / |y| ^ (13) := by
      rw [verticalIntegrand, norm_mul, Complex.norm_I, mul_one]
      exact (contourIntegrand_norm_le_decay n i j _ (hy.trans hr) hs).trans
        (div_le_div_of_nonneg_left (contourIntegrandDecayConstant_pos n).le
          (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hr _))
    have hy2 : 1 ≤ y ^ 2 := by nlinarith [sq_abs y]
    have hp : y ^ 2 ≤ |y| ^ (13) := by
      rw [← sq_abs y]; exact pow_le_pow_right₀ hy1 (by omega)
    have hden : 0 < 1 + y ^ 2 := by positivity
    calc
      ‖verticalIntegrand n i j y‖
          ≤ contourIntegrandDecayConstant n / |y| ^ (13) := hdec
      _ ≤ (2 * contourIntegrandDecayConstant n) / (1 + y ^ 2) := by
        rw [div_le_div_iff₀ (pow_pos (by linarith) _) hden]
        have hC := (contourIntegrandDecayConstant_pos n).le
        nlinarith
      _ = (2 * contourIntegrandDecayConstant n) * ‖g y‖ := by
        simp only [g, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden), div_eq_mul_inv]
  have htop : verticalIntegrand n i j =O[atTop] g :=
    Asymptotics.isBigO_iff.mpr ⟨2 * contourIntegrandDecayConstant n,
      (eventually_ge_atTop (contourDecayRadius n)).mono fun y hy =>
        hbound y (hy.trans (le_abs_self y))⟩
  have hbot : verticalIntegrand n i j =O[atBot] g :=
    Asymptotics.isBigO_iff.mpr ⟨2 * contourIntegrandDecayConstant n,
      (eventually_le_atBot (-contourDecayRadius n)).mono fun y hy =>
        hbound y (by linarith [neg_le_abs y])⟩
  exact (verticalIntegrand_continuous n i j).locallyIntegrable
    |>.integrable_of_isBigO_atBot_atTop hbot (integrable_inv_one_add_sq.integrableAtFilter _)
      htop (integrable_inv_one_add_sq.integrableAtFilter _)

def verticalIntegral (n i j : ℕ) : ℂ := ∫ y : ℝ, verticalIntegrand n i j y

def verticalTruncation (n i j : ℕ) (q : ℝ) : ℂ :=
  ∫ y in -q..q, verticalIntegrand n i j y

def horizontalClosingIntegral (n i j q : ℕ) (y : ℝ) : ℂ :=
  ∫ x in contourAbscissa n..((q : ℝ) + 1 / 2),
    contourIntegrand n i j ((x : ℂ) + (y : ℂ) * Complex.I)

def rightClosingIntegral (n i j q : ℕ) : ℂ :=
  ∫ y in -(q : ℝ)..(q : ℝ),
    contourIntegrand n i j (((q : ℂ) + 1 / 2) + (y : ℂ) * Complex.I) * Complex.I

def clockwiseRectangleIntegral (n i j q : ℕ) : ℂ :=
  verticalTruncation n i j q +
    horizontalClosingIntegral n i j q q -
    rightClosingIntegral n i j q -
    horizontalClosingIntegral n i j q (-q)

private theorem edge_bound_simplify (n : ℕ) (r : ℝ) (hr : 0 < r) :
    contourIntegrandDecayConstant n / r ^ (13) * (2 * r) =
      2 * contourIntegrandDecayConstant n / r ^ (12) := by
  rw [show 13 = (12) + 1 by omega, pow_succ]
  field_simp

private theorem integrand_norm_le_of_radius (n : ℕ) (i j : Fin (fourRank n))
    (z : ℂ) (r : ℝ) (hr : contourDecayRadius n ≤ r) (hz : r ≤ ‖z‖)
    (hs : 1 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖) :
    ‖contourIntegrand n i j z‖ ≤
      contourIntegrandDecayConstant n / r ^ (13) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    ((contourDecayRadius_ge_two n).trans hr)
  exact (contourIntegrand_norm_le_decay n i j z (hr.trans hz) hs).trans
    (div_le_div_of_nonneg_left (contourIntegrandDecayConstant_pos n).le
      (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le hz _))

theorem clockwiseRectangleIntegral_tendsto (n : ℕ) (i j : Fin (fourRank n)) :
    Tendsto (fun q : ℕ => clockwiseRectangleIntegral n i j q) atTop
      (𝓝 (verticalIntegral n i j)) := by
  have hvert : Tendsto (fun q : ℕ => verticalTruncation n i j q) atTop
      (𝓝 (verticalIntegral n i j)) :=
    (intervalIntegral_tendsto_integral (verticalIntegrand_integrable n i j)
      tendsto_neg_atTop_atBot tendsto_id).comp tendsto_natCast_atTop_atTop
  have hhor : ∀ (y : ℕ → ℝ), (∀ q, |y q| = q) →
      Tendsto (fun q : ℕ => horizontalClosingIntegral n i j q (y q)) atTop (𝓝 0) := by
    intro y hy
    apply squeeze_zero_norm' (a := fun q : ℕ =>
      2 * contourIntegrandDecayConstant n / (q : ℝ) ^ (12))
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (contourDecayRadius n))] with q hq
      have hq2 : (2 : ℝ) ≤ q := (contourDecayRadius_ge_two n).trans hq
      have hq0 : (0 : ℝ) < q := by linarith
      have hlen : |((q : ℝ) + 1 / 2) - contourAbscissa n| ≤ 2 * (q : ℝ) := by
        have ha : (anchor n : ℝ) ≤ (n : ℝ) := by exact_mod_cast anchor_le n
        dsimp [contourAbscissa, contourDecayRadius] at *
        rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) (anchor n)])]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        ‖horizontalClosingIntegral n i j q (y q)‖
            ≤ (contourIntegrandDecayConstant n / (q : ℝ) ^ (13)) *
                |((q : ℝ) + 1 / 2) - contourAbscissa n| := by
              apply intervalIntegral.norm_integral_le_of_norm_le_const
              intro x _
              apply integrand_norm_le_of_radius n i j _ (q : ℝ) hq
              · simpa [hy q] using Complex.abs_im_le_norm ((x : ℂ) + (y q : ℂ) * Complex.I)
              · apply six_sin_norm_ge_one_of_im
                simpa [hy q] using (show (1 : ℝ) ≤ q by linarith)
        _ ≤ (contourIntegrandDecayConstant n / (q : ℝ) ^ (13)) * (2 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hlen
            (div_nonneg (contourIntegrandDecayConstant_pos n).le (pow_nonneg (Nat.cast_nonneg q) _))
        _ = _ := edge_bound_simplify n q hq0
    · exact tendsto_const_div_pow _ _ (by omega)
  have hright : Tendsto (fun q : ℕ => rightClosingIntegral n i j q) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun q : ℕ =>
      2 * contourIntegrandDecayConstant n / (q : ℝ) ^ (12))
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (contourDecayRadius n))] with q hq
      have hq2 : (2 : ℝ) ≤ q := (contourDecayRadius_ge_two n).trans hq
      have hq0 : (0 : ℝ) < q := by linarith
      calc
        ‖rightClosingIntegral n i j q‖
            ≤ (contourIntegrandDecayConstant n / (q : ℝ) ^ (13)) *
                |(q : ℝ) - -(q : ℝ)| := by
              apply intervalIntegral.norm_integral_le_of_norm_le_const
              intro y _
              rw [norm_mul, Complex.norm_I, mul_one]
              apply integrand_norm_le_of_radius n i j _ (q : ℝ) hq
              · have h : (q : ℝ) + 1 / 2 ≤ ‖((q : ℂ) + 1 / 2) + (y : ℂ) * Complex.I‖ := by
                  simpa using Complex.re_le_norm (((q : ℂ) + 1 / 2) + (y : ℂ) * Complex.I)
                linarith
              · exact six_sin_norm_ge_one_half_integer (q : ℤ) _ (by simp)
        _ = _ := by
          rw [show |(q : ℝ) - -(q : ℝ)| = 2 * (q : ℝ) by
            rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]; ring]
          exact edge_bound_simplify n q hq0
    · exact tendsto_const_div_pow _ _ (by omega)
  have htop := hhor (fun q => (q : ℝ)) (fun q => by simp)
  have hbot := hhor (fun q => -(q : ℝ)) (fun q => by simp)
  simpa only [clockwiseRectangleIntegral, add_zero, sub_zero] using
    ((hvert.add htop).sub hright).sub hbot

private def rectanglePoleSet (n q : ℕ) : Finset ℂ :=
  (Finset.Icc (-(anchor n : ℤ)) (q : ℤ)).image (fun m : ℤ => (m : ℂ))

private theorem rectanglePoleSet_mem (n q : ℕ) (z : ℂ) :
    z ∈ rectanglePoleSet n q ↔
      ∃ m : ℤ, -(anchor n : ℤ) ≤ m ∧ m ≤ (q : ℤ) ∧ (m : ℂ) = z := by
  simp only [rectanglePoleSet, Finset.mem_image, Finset.mem_Icc]; aesop

/-- **Main Vertical Contour Identity**: for every `n` and `i, j < 40 n`, the complete
upward vertical line integral along the anchored half-integer line equals `-(2 π i) * fourFunctional n i j`. -/
theorem verticalIntegral_eq_functional (n : ℕ) (i j : Fin (fourRank n)) :
    verticalIntegral n i j =
      -(2 * (Real.pi : ℂ) * I) * (fourFunctional n i j : ℂ) := by
  classical
  have hrect : ∀ q : ℕ, 1 ≤ q →
      clockwiseRectangleIntegral n i j q =
        -(2 * (Real.pi : ℂ) * I) *
          ∑ v ∈ Finset.range (q + anchor n + 1),
            iteratedDeriv 4 (entryComplex n i j) ((v : ℂ) - (anchor n : ℂ)) / 24 := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hab : contourAbscissa n ≤ (q : ℝ) + 1 / 2 := by
      dsimp [contourAbscissa]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hclock : clockwiseRectangleIntegral n i j q =
        -sixRectBoundary (contourAbscissa n) ((q : ℝ) + 1 / 2) q
          (contourIntegrand n i j) := by
      unfold clockwiseRectangleIntegral sixRectBoundary horizontalClosingIntegral
        rightClosingIntegral verticalTruncation verticalIntegrand contourPoint
      simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hclock]
    obtain ⟨G, hG, he⟩ := finite_principal_removal (rectanglePoleSet n q)
      (Icc (contourAbscissa n) ((q : ℝ) + 1 / 2) ×ℂ Icc (-(q : ℝ)) q)
      (contourIntegrand n i j) (entryComplex n i j)
      (fun z hz hzs => by
        apply contourIntegrand_analyticAt n i j z ((contourAbscissa_in_halfplane n).trans_le hz.1.1)
        intro hs
        obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp hs
        have hzm : z = (m : ℂ) := by
          apply mul_left_cancel₀ (show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero)
          simpa only [mul_comm] using hm
        have hmlo : -(anchor n : ℤ) ≤ m := by
          have hb := hz.1.1; rw [hzm] at hb
          simp only [intCast_re, contourAbscissa] at hb
          have : -(anchor n : ℝ) - 1 < (m : ℝ) := by linarith
          have : -(anchor n : ℤ) - 1 < m := by exact_mod_cast this
          omega
        have hmhi : m ≤ (q : ℤ) := by
          have hb := hz.1.2; rw [hzm] at hb; simp only [intCast_re] at hb
          have : (m : ℝ) < (q : ℝ) + 1 := by linarith
          have : m < (q : ℤ) + 1 := by exact_mod_cast this
          omega
        exact hzs ((rectanglePoleSet_mem n q z).mpr ⟨m, hmlo, hmhi, hzm.symm⟩))
      (fun c hc => by
        obtain ⟨m, hmlo, _, rfl⟩ := (rectanglePoleSet_mem n q c).mp hc
        have hm : contourAbscissa n < (m : ℝ) := by
          have : -(anchor n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmlo
          dsimp [contourAbscissa]; linarith
        have hf : AnalyticAt ℂ (entryComplex n i j) (m : ℂ) :=
          entryComplex_analyticAt n i j _ (by
            simpa using (lt_trans (contourAbscissa_in_halfplane n) hm))
        obtain ⟨A, hA, hK⟩ := sixContourKernel_principal_part m
        refine ⟨fun z => OddZetaSix.B40a.sixPoleTaylorTail (entryComplex n i j) m 5 z +
          entryComplex n i j z * A z, (OddZetaSix.B40a.sixPoleTaylorTail_analytic hf 5).add (hf.mul hA), ?_⟩
        filter_upwards [hK, self_mem_nhdsWithin] with z hz hzm
        rw [contourIntegrand, hz, mul_add, mul_one_div, sixPolePrincipal_exact _ _ _ hzm]; ring)
    have hG' : AnalyticOnNhd ℂ G
        (uIcc (contourAbscissa n) ((q : ℝ) + 1 / 2) ×ℂ uIcc (-(q : ℝ)) q) := by
      simpa only [uIcc_of_le hab, uIcc_of_le (by linarith : -(q : ℝ) ≤ q)] using hG
    have hGint : SixRectIntegrable (contourAbscissa n) ((q : ℝ) + 1 / 2) q G :=
      sixRectIntegrable_of_edges _ _ _ _
        (fun x hx => (hG' _ (by simpa [mem_reProdIm] using And.intro hx (left_mem_uIcc : -(q : ℝ) ∈ uIcc (-(q : ℝ)) q))).continuousAt)
        (fun x hx => (hG' _ (by simpa [mem_reProdIm] using And.intro hx (right_mem_uIcc : (q : ℝ) ∈ uIcc (-(q : ℝ)) q))).continuousAt)
        (fun y hy => (hG' _ (by simpa [mem_reProdIm] using And.intro (right_mem_uIcc : (q : ℝ) + 1 / 2 ∈ uIcc (contourAbscissa n) ((q : ℝ) + 1 / 2)) hy)).continuousAt)
        (fun y hy => (hG' _ (by simpa [mem_reProdIm] using And.intro (left_mem_uIcc : contourAbscissa n ∈ uIcc (contourAbscissa n) ((q : ℝ) + 1 / 2)) hy)).continuousAt)
    have hpb : ∀ c ∈ rectanglePoleSet n q,
        c.im = 0 ∧ contourAbscissa n < c.re ∧ c.re < (q : ℝ) + 1 / 2 := by
      intro c hc
      obtain ⟨m, hmlo, hmhi, rfl⟩ := (rectanglePoleSet_mem n q c).mp hc
      have hlo : -(anchor n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmlo
      have hhi : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmhi
      simp only [intCast_im, intCast_re, contourAbscissa, true_and]
      exact ⟨by linarith, by linarith⟩
    have hpi (c : ℂ) (hc : c ∈ rectanglePoleSet n q) :
        SixRectIntegrable (contourAbscissa n) ((q : ℝ) + 1 / 2) q
          (sixPolePrincipal (entryComplex n i j) c) := by
      have hb := hpb c hc
      have hec : (c.re : ℂ) = c := by apply Complex.ext <;> simp [hb.1]
      rw [← hec]
      exact sixRectIntegrable_principal _ _ _ _ hb.2.1.ne hb.2.2.ne.symm hq0.ne' _
    have hsumInt : SixRectIntegrable (contourAbscissa n) ((q : ℝ) + 1 / 2) q
        (fun z => ∑ c ∈ rectanglePoleSet n q, sixPolePrincipal (entryComplex n i j) c z) :=
      SixRectIntegrable.mk (by convert! IntervalIntegrable.sum _ (fun c hc => (SixRectIntegrable.bottom (hpi c hc))) using 1; funext x; simp)
        (by convert! IntervalIntegrable.sum _ (fun c hc => (SixRectIntegrable.top (hpi c hc))) using 1; funext x; simp)
        (by convert! IntervalIntegrable.sum _ (fun c hc => (SixRectIntegrable.right (hpi c hc))) using 1; funext y; simp [Finset.sum_mul])
        (by convert! IntervalIntegrable.sum _ (fun c hc => (SixRectIntegrable.left (hpi c hc))) using 1; funext y; simp [Finset.sum_mul])
    have hbd_eq : sixRectBoundary (contourAbscissa n) ((q : ℝ) + 1 / 2) q
        (contourIntegrand n i j) =
        (2 * (Real.pi : ℂ) * I) *
          ∑ c ∈ rectanglePoleSet n q, iteratedDeriv 4 (entryComplex n i j) c / 24 := by
      have hhor (x y : ℝ) (hy : y ≠ 0) : (x : ℂ) + (y : ℂ) * I ∉ rectanglePoleSet n q := fun hc =>
        hy (by simpa using (hpb _ hc).1)
      have hver (y x : ℝ) (hx : x = contourAbscissa n ∨ x = (q : ℝ) + 1 / 2) :
          (x : ℂ) + (y : ℂ) * I ∉ rectanglePoleSet n q := fun hc => by
        have hb := (hpb _ hc).2
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
          mul_zero, zero_mul, sub_zero, add_zero] at hb
        rcases hx with rfl | rfl <;> linarith
      have hcongr : sixRectBoundary (contourAbscissa n) ((q : ℝ) + 1 / 2) q
          (contourIntegrand n i j) =
          sixRectBoundary (contourAbscissa n) ((q : ℝ) + 1 / 2) q
            (fun z => G z + ∑ c ∈ rectanglePoleSet n q,
              sixPolePrincipal (entryComplex n i j) c z) := by
        unfold sixRectBoundary
        rw [intervalIntegral.integral_congr (fun x _ => he _ (hhor x (-q) (neg_ne_zero.mpr hq0.ne'))),
            intervalIntegral.integral_congr (fun x _ => he _ (hhor x q hq0.ne')),
            intervalIntegral.integral_congr (fun y _ => congrArg (· * I) (he _ (hver y _ (Or.inr rfl)))),
            intervalIntegral.integral_congr (fun y _ => congrArg (· * I) (he _ (hver y _ (Or.inl rfl))))]
      rw [hcongr, sixRectBoundary_add hGint hsumInt,
        sixRectBoundary_eq_zero_of_analytic _ _ _ _ hG', zero_add]
      have hsum_bd : sixRectBoundary (contourAbscissa n) ((q : ℝ) + 1 / 2) q
          (fun z => ∑ c ∈ rectanglePoleSet n q, sixPolePrincipal (entryComplex n i j) c z) =
          ∑ c ∈ rectanglePoleSet n q,
            sixRectBoundary (contourAbscissa n) ((q : ℝ) + 1 / 2) q
              (sixPolePrincipal (entryComplex n i j) c) := by
        unfold sixRectBoundary
        simp only [Finset.sum_mul]
        rw [intervalIntegral.integral_finsetSum (fun c hc => (SixRectIntegrable.bottom (hpi c hc))),
            intervalIntegral.integral_finsetSum (fun c hc => (SixRectIntegrable.top (hpi c hc))),
            intervalIntegral.integral_finsetSum (fun c hc => (SixRectIntegrable.right (hpi c hc))),
            intervalIntegral.integral_finsetSum (fun c hc => (SixRectIntegrable.left (hpi c hc)))]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum_bd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      have hb := hpb c hc
      have hec : (c.re : ℂ) = c := by apply Complex.ext <;> simp [hb.1]
      have hf := entryComplex_analyticAt n i j c
        ((contourAbscissa_in_halfplane n).trans hb.2.1)
      simpa only [hec] using sixRectBoundary_principal
        (contourAbscissa n) ((q : ℝ) + 1 / 2) q c.re hb.2.1 hb.2.2 hq0
        (entryComplex n i j) (by simpa only [hec] using hf)
    rw [hbd_eq, ← neg_mul]
    congr 1
    have hset : rectanglePoleSet n q =
        (Finset.range (q + anchor n + 1)).image (fun v : ℕ => (v : ℂ) - (anchor n : ℂ)) := by
      ext z
      rw [rectanglePoleSet_mem, Finset.mem_image]
      constructor
      · rintro ⟨m, hmlo, hmhi, rfl⟩
        have hm0 : 0 ≤ m + (anchor n : ℤ) := by omega
        refine ⟨(m + (anchor n : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        have hv : (((m + (anchor n : ℤ)).toNat : ℕ) : ℤ) = m + (anchor n : ℤ) := Int.toNat_of_nonneg hm0
        have hvC : ((m + (anchor n : ℤ)).toNat : ℂ) = (m : ℂ) + (anchor n : ℂ) := by exact_mod_cast hv
        rw [hvC]; ring
      · rintro ⟨v, hv, rfl⟩
        have hv' := Finset.mem_range.mp hv
        exact ⟨(v : ℤ) - (anchor n : ℤ), by omega, by omega, by push_cast; rfl⟩
    rw [hset, Finset.sum_image]
    intro a _ b _ h1
    have h2 : (a : ℂ) = b := by linear_combination h1
    exact_mod_cast h2
  have hlim : Tendsto (fun q : ℕ => ∑ v ∈ Finset.range (q + anchor n + 1),
      iteratedDeriv 4 (entryComplex n i j) ((v : ℂ) - (anchor n : ℂ)) / 24)
      atTop (𝓝 (fourFunctional n i j : ℂ)) :=
    (hasSum_contour_residue_series n i j).tendsto_sum_nat.comp
      (tendsto_atTop.mpr fun b => eventually_atTop.2 ⟨b, fun q hq => by omega⟩)
  have hr := hlim.const_mul (-(2 * (Real.pi : ℂ) * I))
  have he : (fun q : ℕ => clockwiseRectangleIntegral n i j q) =ᶠ[atTop]
      (fun q : ℕ => -(2 * (Real.pi : ℂ) * I) *
        ∑ v ∈ Finset.range (q + anchor n + 1),
          iteratedDeriv 4 (entryComplex n i j) ((v : ℂ) - (anchor n : ℂ)) / 24) :=
    (eventually_ge_atTop 1).mono hrect
  exact tendsto_nhds_unique (clockwiseRectangleIntegral_tendsto n i j) (hr.congr' he.symm)


end OddZetaFour.G46.Analysis
