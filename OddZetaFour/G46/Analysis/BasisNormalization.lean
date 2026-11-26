import OddZetaFour.G46.Model
import OddZetaSix.B40a.Analysis.Normalization
import Batteries.Tactic.OpenPrivate

/-! The G46 even-basis normalization uses the same factorial and weighted
logarithm estimates as B40a, with matrix size `70 n` and scale `46 n`. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open OddZetaSix Polynomial Finset Filter MeasureTheory Set Complex
open scoped BigOperators Topology Interval

open private factorialLogError factorialLogError_bounds weightedLogSum weightedLogIntegral
  weightedLogSum_bounds sum_natCast leadingCoeff_log from OddZetaSix.B40a.Analysis.Normalization

private theorem normalizer_nonneg (n : ℕ) : 0 ≤ normalizer n := by unfold normalizer; positivity

/-- Basis normalization product `∏_{i < 70 n} ((evenBasis i).leadingCoeff)^2 * (46 n)^(4i)`. -/
def basisNormalization (n : ℕ) : ℝ :=
  ∏ i : Fin (fourRank n), ((evenBasis i.val).leadingCoeff : ℝ) ^ 2 * (46 * (n : ℝ)) ^ (4 * i.val)

theorem basisNormalization_pos (n : ℕ) (hn : 0 < n) : 0 < basisNormalization n := by
  apply Finset.prod_pos
  intro i _
  have he : (0 : ℝ) < (evenBasis i.val).leadingCoeff := by exact_mod_cast evenBasis_leadingCoeff_pos i.val
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- Exact quadratic normalization rate limit `θ(3 - 2 log(2θ))` at `θ = 70/46`. -/
private theorem basisNormalization_log_rate_exact :
    Tendsto (fun n : ℕ => Real.log (basisNormalization n) / normalizer n)
      atTop (𝓝 ((105 : ℝ) / 23 + 70 / 23 * Real.log (23 / 70))) := by
  let main (n : ℕ) : ℝ :=
    (14700 + 9800 * Real.log (23 / 70)) * (n : ℝ) ^ 2 -
      140 * (n : ℝ) * Real.log (23 * (n : ℝ)) - 140 * (n : ℝ) - 1 + (140 * (n : ℝ) - 2) * Real.log 2
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      main n - 140 * (n : ℝ) * (1 + Real.log (140 * (n : ℝ))) ≤
          Real.log (basisNormalization n) ∧
        Real.log (basisNormalization n) ≤
          main n + 280 * (n : ℝ) * Real.log (70 * (n : ℝ)) := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h46n : (0 : ℝ) < 46 * n := by positivity
    have he (i : ℕ) : (0 : ℝ) < (evenBasis i).leadingCoeff := by
      exact_mod_cast evenBasis_leadingCoeff_pos i
    have hlog_sum : Real.log (basisNormalization n) =
        (140 * (n : ℝ) - 2) * Real.log 2 -
          2 * (∑ i ∈ range (70 * n), Real.log ((2 * i).factorial : ℝ)) +
          140 * (n : ℝ) * (70 * (n : ℝ) - 1) * Real.log (46 * (n : ℝ)) := by
      rw [basisNormalization, Real.log_prod (fun i _ =>
        mul_ne_zero (pow_ne_zero 2 (he i.val).ne') (pow_ne_zero _ h46n.ne'))]
      have hrow (i : ℕ) :
          Real.log (((evenBasis i).leadingCoeff : ℝ) ^ 2 * (46 * (n : ℝ)) ^ (4 * i)) =
            2 * Real.log ((evenBasis i).leadingCoeff : ℝ) + (4 * Real.log (46 * (n : ℝ))) * (i : ℝ) := by
        rw [Real.log_mul (pow_ne_zero 2 (he i).ne') (pow_ne_zero _ h46n.ne'),
          Real.log_pow, Real.log_pow]; push_cast; ring
      simp_rw [hrow]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        2 * Real.log ((evenBasis i).leadingCoeff : ℝ) + (4 * Real.log (46 * (n : ℝ))) * (i : ℝ)) (fourRank n)]
      unfold fourRank
      simp_rw [leadingCoeff_log]
      have hif : (∑ i ∈ range (70 * n), if i = 0 then Real.log 2 else 0) = Real.log 2 := by
        simp [show 0 < 70 * n by omega]
      simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hif, sum_natCast]
      push_cast; ring
    let fErr : ℝ := ∑ i ∈ range (70 * n), factorialLogError (2 * i)
    have hfErr_bnds : 0 ≤ fErr ∧ fErr ≤ 70 * (n : ℝ) * (1 + Real.log (140 * (n : ℝ))) := by
      constructor
      · exact Finset.sum_nonneg fun i _ => (factorialLogError_bounds (2 * i)).1
      · calc
          fErr ≤ ∑ _i ∈ range (70 * n), (1 + Real.log (140 * (n : ℝ))) := by
            apply Finset.sum_le_sum; intro i hi
            by_cases hi0 : i = 0
            · subst i
              simp only [Nat.mul_zero, factorialLogError, Nat.factorial_zero, Nat.cast_one,
                Real.log_one, Nat.cast_zero, Real.log_zero, zero_mul, sub_zero]
              have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
              linarith [Real.log_nonneg (show (1 : ℝ) ≤ 140 * (n : ℝ) by linarith)]
            · have hip : (0 : ℝ) < (2 * i : ℕ) := by
                exact_mod_cast Nat.mul_pos (by omega : 0 < 2) (Nat.pos_of_ne_zero hi0)
              have hiR : (i : ℝ) < 70 * (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
              have hlog := Real.log_le_log hip (show ((2 * i : ℕ) : ℝ) ≤ 140 * (n : ℝ) by
                push_cast; linarith)
              linarith [(factorialLogError_bounds (2 * i)).2]
          _ = _ := by simp; ring
    have hdecomp : Real.log (basisNormalization n) =
        main n + 4 * (weightedLogIntegral (70 * (n : ℝ)) - weightedLogSum (70 * n)) - 2 * fErr := by
      have hterm (i : ℕ) : Real.log ((2 * i).factorial : ℝ) =
          (2 * Real.log 2) * (i : ℝ) + 2 * ((i : ℝ) * Real.log (i : ℝ)) - 2 * (i : ℝ) +
            factorialLogError (2 * i) := by
        rcases eq_or_ne i 0 with rfl | hi
        · simp [factorialLogError]
        · unfold factorialLogError
          rw [Nat.cast_mul, Nat.cast_ofNat,
            Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Nat.cast_ne_zero.mpr hi)]
          ring
      have hlog46 : Real.log (46 * (n : ℝ)) = Real.log 2 + Real.log (23 * (n : ℝ)) := by
        rw [show 46 * (n : ℝ) = 2 * (23 * (n : ℝ)) by ring,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
      have hlog_ratio : Real.log (23 * (n : ℝ)) - Real.log (70 * (n : ℝ)) = Real.log (23 / 70) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp
      rw [hlog_sum]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_natCast]
      change (140 * (n : ℝ) - 2) * Real.log 2 -
          2 * (2 * Real.log 2 * ((70 * n : ℕ) * ((70 * n : ℕ) - 1) / 2) +
            2 * weightedLogSum (70 * n) - 2 * ((70 * n : ℕ) * ((70 * n : ℕ) - 1) / 2) + fErr) +
          140 * (n : ℝ) * (70 * (n : ℝ) - 1) * Real.log (46 * (n : ℝ)) = _
      dsimp only [main, weightedLogIntegral]
      rw [hlog46]
      push_cast
      linear_combination 9800 * (n : ℝ) ^ 2 * hlog_ratio
    have hws := weightedLogSum_bounds (70 * n) (by omega)
    push_cast at hws
    constructor <;> linarith
  have hlog_div : ∀ c : ℝ, c ≠ 0 →
      Tendsto (fun n : ℕ => Real.log (c * (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    intro c hc
    have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq] using!
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.log c)).add h1
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Real.log_mul hc (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)), add_div]
  have hi : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hmain_lim : Tendsto (fun n : ℕ => main n / normalizer n)
      atTop (𝓝 ((105 : ℝ) / 23 + 70 / 23 * Real.log (23 / 70))) := by
    have hc : Tendsto (fun _ : ℕ => (105 : ℝ) / 23 + 70 / 23 * Real.log (23 / 70))
        atTop (𝓝 ((105 : ℝ) / 23 + 70 / 23 * Real.log (23 / 70))) := tendsto_const_nhds
    have h := (((hc.sub ((hlog_div 23 (by norm_num)).const_mul (140 / 3220))).sub
      (hi.const_mul (140 / 3220))).sub ((hi.pow 2).const_mul (1 / 3220))).add
      (((hi.const_mul (140 / 3220)).sub ((hi.pow 2).const_mul (2 / 3220))).mul_const (Real.log 2))
    norm_num only [mul_zero, sub_zero, zero_pow, zero_sub, zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [normalizer]; dsimp only [main]; field_simp; ring
  have hlo_err : Tendsto (fun n : ℕ => 140 * (n : ℝ) * (1 + Real.log (140 * (n : ℝ))) / normalizer n)
      atTop (𝓝 0) := by
    have h := (hi.add (hlog_div 140 (by norm_num))).const_mul (140 / 3220)
    simp only [add_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [normalizer]; field_simp
  have hhi_err : Tendsto (fun n : ℕ => 280 * (n : ℝ) * Real.log (70 * (n : ℝ)) / normalizer n)
      atTop (𝓝 0) := by
    have h := (hlog_div 70 (by norm_num)).const_mul (280 / 3220)
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [normalizer]; field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hmain_lim.sub hlo_err)
    (by simpa only [add_zero] using hmain_lim.add hhi_err)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simpa only [sub_div] using div_le_div_of_nonneg_right (hbounds n hn).1 (normalizer_nonneg n)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simpa only [add_div] using div_le_div_of_nonneg_right (hbounds n hn).2 (normalizer_nonneg n)


/-- Coefficient of the basis normalization after dividing the log by `3220 n²`. -/
def basisRate : ℝ := (70 / 46 : ℝ) * (3 - 2 * Real.log (2 * (70 / 46 : ℝ)))

theorem basisNormalization_log_rate :
    Tendsto (fun n : ℕ => Real.log (basisNormalization n) / normalizer n)
      atTop (𝓝 basisRate) := by
  have hl : Real.log (2 * (70 / 46 : ℝ)) = -Real.log (23 / 70 : ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  unfold basisRate
  rw [hl]
  convert basisNormalization_log_rate_exact using 3 <;> ring

theorem basisNormalization_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      basisNormalization n ≤ Real.exp ((basisRate + ε) * normalizer n) := by
  have hu := basisNormalization_log_rate.eventually_lt_const
    (show basisRate < basisRate + ε by linarith)
  filter_upwards [hu, eventually_gt_atTop (0 : ℕ)] with n hup hn
  have hnorm_pos : 0 < normalizer n := by
    rw [normalizer]
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  exact Real.le_exp_of_log_le ((div_lt_iff₀ hnorm_pos).mp hup).le

end OddZetaFour.G46.Analysis
