import OddZetaFour.G46.Arithmetic.SmallPrimeErrors
import OddZetaFour.G46.Arithmetic.BoundaryRate

/-! Any finite set of rational frequency walls makes a vanishing
contribution, including frequencies below one half. -/

noncomputable section

open Filter Finset
open scoped Topology

namespace OddZetaFour.G46.Arithmetic

theorem primeExponent_mul_log_le_all (n p : ℕ) [Fact p.Prime] (hn : 0<n) :
    primeExponent n p * Real.log (p : ℝ) ≤
      980*(n : ℝ)*Real.log (140*(n : ℝ)) := by
  have hpr : p.Prime := Fact.out
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
  have hpow : (p : ℝ)^Nat.log p (140*n) ≤ 140*(n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self p (by positivity : 140*n ≠ 0)
  have hl := Real.log_le_log (by positivity : 0 < (p : ℝ)^Nat.log p (140*n)) hpow
  rw [Real.log_pow] at hl
  calc
    _ ≤ (980*(n : ℝ))*(Nat.log p (140*n) : ℝ)*Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right (primeExponent_allPrimes_le n p) hlog
    _ = (980*(n : ℝ))*((Nat.log p (140*n) : ℝ)*Real.log (p : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem all_frequencyWallCost_tendsto_zero (walls : Finset ℚ) :
    Tendsto (fun n : ℕ =>
      (∑ p ∈ frequencyWallPrimes walls n, primeExponent n p * Real.log (p : ℝ)) /
        normalizer n) atTop (nhds 0) := by
  apply exceptionalCost_rate_zero (frequencyWallPrimes walls) walls.card 980 140
    (by norm_num) (by norm_num)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine Finset.card_le_card_of_injOn (fun p : ℕ => (p : ℚ)/(n : ℚ))
      (fun p hp => (mem_filter.mp hp).2) ?_
    intro a ha b hb hab
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp only at hab
    field_simp [hnq] at hab
    exact_mod_cast hab
  · intro n p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    intro p hp
    let : Fact p.Prime := ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
    exact primeExponent_mul_log_le_all n p hn

theorem signed_all_frequencyWallCost_eventually_le (walls : Finset ℚ) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop,
      (∑ p ∈ frequencyWallPrimes walls n, signedPrimeExponent n p * Real.log (p : ℝ)) /
        normalizer n ≤ δ := by
  have hlim := (all_frequencyWallCost_tendsto_zero walls).eventually (gt_mem_nhds hδ)
  filter_upwards [hlim] with n h
  apply le_trans _ h.le
  apply div_le_div_of_nonneg_right _ (by unfold normalizer; positivity)
  apply sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  exact mul_le_mul_of_nonneg_right (signedPrimeExponent_le_primeExponent n p)
    (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))

end OddZetaFour.G46.Arithmetic
