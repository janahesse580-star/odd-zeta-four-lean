import OddZetaFour.G46.Analysis.WeightedContour
import OddZetaFour.G46.Analysis.WitnessConstant
import OddZetaFour.G46.Certificate.Analytic.Stage1B.FiniteBridge

/-! Combine the one-variable contour estimate and the Jensen energy estimate
with the exact finite budget. -/

noncomputable section
namespace OddZetaFour.G46.Analysis

open Filter
open scoped Topology
open Certificate.Analytic (unit)

private abbrev scalarBudget : ℝ :=
  (Certificate.Analytic.Stage1B.scalarCap:ℝ)/unit

private theorem analytic_budget_margin :
    (Certificate.Analytic.Stage1B.constantCap:ℝ)/unit + scalarBudget +
      3*(1/10000:ℝ) ≤ (-6110/1000:ℝ) := by
  have h : ((Certificate.Analytic.Stage1B.analyticCap:ℚ)/unit) =
      (-6110891966/1000000000:ℚ) :=
    Certificate.Analytic.Stage1B.analyticRateExact
  have h' := congrArg ((↑) : ℚ → ℝ) h
  push_cast at h'
  have hs := congrArg ((↑) : ℤ → ℝ)
    Certificate.Analytic.Stage1B.constantAndScalar
  push_cast at hs
  unfold scalarBudget
  rw [←add_div,hs]
  linarith only [h']

theorem eventually_abs_det_le_of_contour_and_energy
    (hEnergy : (Certificate.Analytic.Stage1B.jensenLower:ℝ)/unit ≤ energy)
    (hScalar : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ᶠ q : ℕ in atTop, oneIntegral n q ≤
        Real.exp (46*(n:ℝ)*(scalarBudget+blockFactorialConstant+δ))) :
    ∀ᶠ n : ℕ in atTop, |(fourFunctional n).det| ≤
      Real.exp ((-6110/1000:ℝ)*normalizer n) := by
  let δ : ℝ := 1/10000
  have hδ : 0 < δ := by norm_num [δ]
  have hConst : basisRate + blockFactorialConstant - (70/46:ℝ)*energy ≤
      (Certificate.Analytic.Stage1B.constantCap:ℝ)/unit := by
    have h := checked_constant_sound Certificate.Analytic.Stage1B.constantChecked hEnergy
    unfold basisRate
    linarith only [h]
  filter_upwards [eventually_gt_atTop (0:ℕ), hScalar δ hδ,
    basisNormalization_eventually_le δ hδ, correction_rate.eventually_lt_const hδ]
    with n hn hs hb he
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN : 0 < normalizer n := by unfold normalizer; positivity
  have hε : 0 < 1/(n:ℝ) := by positivity
  have hmain := actual_det_bound_of_oneIntegral n hn hε _ hs
  have hErr := (div_lt_iff₀ hN).mp he
  have hr : (fourRank n:ℝ)^2 = (70/46:ℝ)*normalizer n := by
    unfold fourRank normalizer
    push_cast
    ring
  have hr' : (fourRank n:ℝ)*(46*(n:ℝ)*(scalarBudget+blockFactorialConstant+δ)) =
      normalizer n*(scalarBudget+blockFactorialConstant+δ) := by
    unfold fourRank normalizer
    push_cast
    ring
  apply hmain.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
    (pow_nonneg (Real.exp_pos _).le _)).trans ?_)
  rw [← Real.exp_add, ←Real.exp_nat_mul, ←Real.exp_add, Real.exp_le_exp,hr,hr']
  have hbudget : basisRate + blockFactorialConstant - (70/46:ℝ)*energy +
      scalarBudget + 3*δ ≤ (-6110/1000:ℝ) :=
    by
      have hmargin := analytic_budget_margin
      change (Certificate.Analytic.Stage1B.constantCap:ℝ)/unit + scalarBudget +
        3*δ ≤ (-6110/1000:ℝ) at hmargin
      linarith only [hConst,hmargin]
  nlinarith only [mul_le_mul_of_nonneg_right hbudget hN.le,hErr]

end OddZetaFour.G46.Analysis
