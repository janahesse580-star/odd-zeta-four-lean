import OddZetaFour.G46.Arithmetic.ExceptionalPrimes
import OddZetaFour.G46.Arithmetic.WeightedPNT

/-! The actual exceptional-prime cost at fixed rational walls above one half. -/

noncomputable section

open Filter Finset
open scoped Topology

namespace OddZetaFour.G46.Arithmetic

def frequencyWallPrimes (walls : Finset ℚ) (n : ℕ) : Finset ℕ :=
  (Nat.primesLE (140*n)).filter (fun p : ℕ => (p : ℚ) / (n : ℚ) ∈ walls)

private theorem frequencyWallPrimes_coarse (walls : Finset ℚ) (n : ℕ) (hn : 560 ≤ n)
    (hw : ∀ q ∈ walls, 1/2 < q) (p : ℕ) (hp : p ∈ frequencyWallPrimes walls n) :
    p.Prime ∧ 2 < p ∧ n < 2*p ∧ 140*n < p^2 ∧ p ≤ 140*n := by
  have hcop := mem_filter.mp hp
  obtain ⟨hmax,hprime⟩ := Nat.mem_primesLE.mp hcop.1
  have hnq : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hP := (lt_div_iff₀ hnq).mp (hw _ hcop.2)
  have hhalf : (n : ℚ) < 2*(p : ℚ) := by linarith only [hP]
  have hn2 : n < 2*p := by exact_mod_cast hhalf
  have hlarge : 280 < p := by omega
  have hs : 140*n < p^2 := calc
    140*n < 140*(2*p) := Nat.mul_lt_mul_of_pos_left hn2 (by decide)
    _ = 280*p := by ring
    _ < p^2 := by simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right hlarge hprime.pos
  exact ⟨hprime, by omega, hn2, hs, hmax⟩

theorem frequencyWallCost_le (walls : Finset ℚ) (n : ℕ) (hn : 560 ≤ n)
    (hw : ∀ q ∈ walls, 1/2 < q) :
    (∑ p ∈ frequencyWallPrimes walls n, primeExponent n p * Real.log (p : ℝ)) ≤
      (walls.card : ℝ)*(2300*(fourRank n : ℝ)*Real.log (140*(n : ℝ))) := by
  exact exceptional_primeSum_le n (by omega) _ walls
    (fun p hp => frequencyWallPrimes_coarse walls n hn hw p hp)
    (fun p hp => (mem_filter.mp hp).2)

theorem frequencyWallCost_tendsto_zero (walls : Finset ℚ)
    (hw : ∀ q ∈ walls, 1/2 < q) :
    Tendsto (fun n : ℕ =>
      (∑ p ∈ frequencyWallPrimes walls n, primeExponent n p * Real.log (p : ℝ)) /
        normalizer n) atTop (nhds 0) := by
  have hlim := (log_scaled_div_nat_tendsto_zero 140 (by norm_num)).const_mul
    ((walls.card : ℝ) * 2300 * 70 / 3220)
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with n
    apply div_nonneg _ (by unfold normalizer; positivity)
    apply sum_nonneg
    intro p hp
    have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    exact mul_nonneg (primeExponent_nonneg n p)
      (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
  · filter_upwards [eventually_ge_atTop (560 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine (div_le_div_of_nonneg_right (frequencyWallCost_le walls n hn hw)
      (normalizer_pos n (by omega)).le).trans (le_of_eq ?_)
    unfold normalizer fourRank
    push_cast
    field_simp [hnR.ne']

theorem signed_frequencyWallCost_eventually_le (walls : Finset ℚ)
    (hw : ∀ q ∈ walls, 1/2 < q) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (∑ p ∈ frequencyWallPrimes walls n, signedPrimeExponent n p * Real.log (p : ℝ)) /
        normalizer n ≤ δ := by
  have hlim := (frequencyWallCost_tendsto_zero walls hw).eventually (gt_mem_nhds hδ)
  filter_upwards [hlim] with n h
  apply le_trans _ h.le
  apply div_le_div_of_nonneg_right _ (by unfold normalizer; positivity)
  apply sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  exact mul_le_mul_of_nonneg_right (signedPrimeExponent_le_primeExponent n p)
    (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))

end OddZetaFour.G46.Arithmetic

