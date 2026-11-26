import OddZetaFour.G46.Arithmetic.AllPrimesCoarse
import OddZetaFour.G46.Arithmetic.WeightedPNT
import OddZetaSix.SixPNTBridge

/-! Global control of the higher prime-power error, and removal of a
positive frequency cutoff at the bottom of the small band. Adapted from
B40a Arithmetic.Periodic and SixPNTBridge (MIT license). -/
noncomputable section

open Filter Finset
open scoped Topology

namespace OddZetaFour.G46.Arithmetic

/-- Exact contribution from the higher powers, up to the fixed size bound. -/
noncomputable def allHigherPowerCost (n : ℕ) : ℝ :=
  (980*(n : ℝ)) *
    ∑ p ∈ (Finset.range (Nat.sqrt (140*n)+1)).filter Nat.Prime,
      ((Nat.log p (140*n)-1 : ℕ) : ℝ) * Real.log p

theorem allHigherPowerCost_nonneg (n : ℕ) : 0 ≤ allHigherPowerCost n := by
  unfold allHigherPowerCost
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))

theorem allHigherPowerCost_rate_zero :
    Tendsto (fun n : ℕ => allHigherPowerCost n / (3220*(n : ℝ)^2)) atTop (𝓝 0) := by
  have hlim := OddZetaSix.sqrt_mul_log_div_nat_tendsto_zero
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (allHigherPowerCost_nonneg _) (by positivity)) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (55 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hlog : Real.log (140 * (n : ℝ)) ≤ 2*Real.log (55 * (n : ℝ)) := by
    have hpowlog : Real.log ((55 * (n : ℝ))^2) = 2*Real.log (55*(n : ℝ)) := by
      simpa using Real.log_pow (55*(n : ℝ)) 2
    rw [← hpowlog]
    apply Real.log_le_log (by positivity)
    nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr hn1)]
  let s := (Finset.range (Nat.sqrt (140*n)+1)).filter Nat.Prime
  have hsize : (s.card : ℝ) ≤ (Nat.sqrt (140*n+2)+1 : ℕ) := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans
      (by simpa using Nat.succ_le_succ (Nat.sqrt_le_sqrt (show 140*n ≤ 140*n+2 by omega))))
  have hsum :
      (∑ p ∈ s, ((Nat.log p (140*n)-1 : ℕ) : ℝ) * Real.log p) ≤
        (Nat.sqrt (140*n+2)+1 : ℕ) * (2*Real.log (55*(n : ℝ))) := by
    calc
      _ ≤ ∑ _p ∈ s, 2 * Real.log (55*(n : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpr := (Finset.mem_filter.mp hp).2
        have hpR : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        have hpn : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
        have hpow : (p : ℝ)^Nat.log p (140*n) ≤ (140 : ℝ)*n := by
          exact_mod_cast Nat.pow_log_le_self p (show 140*n ≠ 0 by positivity)
        have hpLog := Real.log_le_log (by positivity : 0 < (p : ℝ)^Nat.log p (140*n)) hpow
        rw [Real.log_pow] at hpLog
        have hh : ((Nat.log p (140*n)-1 : ℕ) : ℝ) ≤ (Nat.log p (140*n) : ℝ) :=
          by exact_mod_cast Nat.sub_le _ _
        exact (mul_le_mul_of_nonneg_right hh (Real.log_nonneg hpn)).trans (hpLog.trans hlog)
      _ = (s.card : ℝ) * (2*Real.log (55*(n : ℝ))) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity)
  have hnum :
      allHigherPowerCost n ≤ (980*(n : ℝ)) *
          ((Nat.sqrt (140*n+2)+1 : ℕ) * (2*Real.log (55*(n : ℝ)))) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  apply (div_le_div_of_nonneg_right hnum (by positivity)).trans
  have heq :
      (980*(n : ℝ)) * ((Nat.sqrt (140*n+2)+1 : ℕ) * (2*Real.log (55*(n : ℝ)))) /
          (3220*(n : ℝ)^2) =
        (1960/3220 : ℝ) *
          ((Nat.sqrt (140*n+2)+1 : ℕ) * Real.log (55*(n : ℝ)) / (n : ℝ)) := by
    field_simp [hnpos.ne']
    <;> ring
  rw [heq]
  have hnneg : 0 ≤ ((Nat.sqrt (140*n+2)+1 : ℕ) : ℝ) *
        Real.log (55*(n : ℝ)) / (n : ℝ) := by positivity
  exact mul_le_of_le_one_left hnneg (by norm_num)


/-- The contribution of all layers above the first can be written as a sum
over primes up to the square root, with no loss from dropping larger primes. -/
theorem all_higher_power_support {n p : ℕ} (hn : 0<n) (hp : p.Prime)
    (h : 0 < Nat.log p (140*n)-1) : p ≤ Nat.sqrt (140*n) := by
  apply Nat.le_sqrt'.mpr
  apply (Nat.le_log_iff_pow_le hp.one_lt (by omega : 140*n ≠ 0)).mp
  omega

theorem all_higher_power_full_sum_eq (n : ℕ) (hn : 0<n) :
    (980*(n : ℝ)) *
      (∑ p ∈ (Finset.range (140*n+1)).filter Nat.Prime,
        ((Nat.log p (140*n)-1 : ℕ) : ℝ) * Real.log p) = allHigherPowerCost n := by
  unfold allHigherPowerCost
  congr 1
  symm
  apply Finset.sum_subset
  · intro x hx
    have ht := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,ht.2⟩
    have h := Nat.sqrt_le_self (140*n)
    have hx' := Finset.mem_range.mp ht.1
    omega
  · intro p hp hpout
    have hpr := (Finset.mem_filter.mp hp).2
    have hz : Nat.log p (140*n)-1 = 0 := by
      by_contra h
      have hle := all_higher_power_support hn hpr (Nat.pos_of_ne_zero h)
      exact hpout (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hpr⟩)
    simp [hz]

theorem primeExponent_allPrimes_le (n p : ℕ) [Fact p.Prime] :
    primeExponent n p ≤ (980*(n : ℝ)) * (Nat.log p (140*n) : ℝ) := by
  have h := content_coarse_allPrimes n p
  have hi : max 0 (-padicValRat p (content n)) ≤
      980*(n : ℤ)*(Nat.log p (140*n) : ℤ) := by
    apply max_le (by positivity)
    simpa [fourRank,← mul_assoc] using h
  unfold primeExponent
  exact_mod_cast hi

/-- The first-layer term of the tiny band is controlled by the exact
Chebyshev sum. The second term bounds all higher layers simultaneously. -/
theorem tiny_signed_cost_le_theta_plus_higher (n : ℕ) (hn : 0<n)
    (ε : ℝ) (hε : 0≤ε) (hlarge : ε≤140) :
    scaledCost n 0 ε ≤
      ((980*(n : ℝ))*Chebyshev.theta (ε*(n : ℝ)) + allHigherPowerCost n) /
        normalizer n := by
  unfold scaledCost
  apply div_le_div_of_nonneg_right _ (by unfold normalizer; positivity)
  let S := scaledPrimes n 0 ε
  let T := (Finset.range (140*n+1)).filter Nat.Prime
  have hS (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ (p : ℝ) ≤ ε*n := by
    have ht := (mem_scaledPrimes hε).mp hp
    exact ⟨ht.1,ht.2.2⟩
  have hsub : S ⊆ T := by
    intro p hp
    have hpmax : (p : ℝ) ≤ 140*(n : ℝ) :=
      (hS p hp).2.trans (mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg _))
    have hpn : p ≤ 140*n := by exact_mod_cast hpmax
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(hS p hp).1⟩
  have hlog_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hdecomp (p : ℕ) (hp : p ∈ S) :
      (Nat.log p (140*n) : ℝ) = 1 + ((Nat.log p (140*n)-1 : ℕ) : ℝ) := by
    have hp' := (hS p hp).1
    have hple : p ≤ 140*n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hsub hp)).1)
    have hlog₁ : 1 ≤ Nat.log p (140*n) :=
      (Nat.le_log_iff_pow_le hp'.one_lt (by omega)).mpr (by simpa using hple)
    rw [Nat.cast_sub hlog₁, Nat.cast_one, add_sub_cancel]
  have htheta : (∑ p ∈ S, Real.log (p : ℝ)) = Chebyshev.theta (ε*(n : ℝ)) := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    have heq : S = Nat.primesLE ⌊ε*(n : ℝ)⌋₊ := by
      ext p
      simp only [S, scaledPrimes, mem_filter, Nat.mem_primesLE, zero_mul]
      constructor
      · exact And.left
      · intro hp
        exact ⟨hp, by exact_mod_cast hp.2.pos⟩
    rw [heq]
  calc
    (∑ p ∈ S, signedPrimeExponent n p * Real.log (p : ℝ))
        ≤ ∑ p ∈ S, (980*(n : ℝ))*(1 + ((Nat.log p (140*n)-1 : ℕ) : ℝ)) *
          Real.log (p : ℝ) := by
      apply sum_le_sum
      intro p hp
      let : Fact p.Prime := ⟨(hS p hp).1⟩
      have hv := (signedPrimeExponent_le_primeExponent n p).trans (primeExponent_allPrimes_le n p)
      rw [hdecomp p hp] at hv
      exact mul_le_mul_of_nonneg_right hv (hlog_nonneg (hS p hp).1)
    _ = (980*(n : ℝ))*Chebyshev.theta (ε*(n : ℝ)) +
        (980*(n : ℝ))*(∑ p ∈ S, ((Nat.log p (140*n)-1 : ℕ) : ℝ)*Real.log (p : ℝ)) := by
      rw [← htheta, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ _ := by
      rw [← all_higher_power_full_sum_eq n hn]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 980*(n : ℝ)))
      exact sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
        mul_nonneg (Nat.cast_nonneg _) (hlog_nonneg (mem_filter.mp hp).2))

/-- Letting the low frequency cutoff tend to zero loses no constant in
the limiting small-band estimate. -/
theorem tiny_signed_cost_rate (ε : ℝ) (hε : 0<ε) (hlarge : ε≤140)
    (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n 0 ε ≤ (980/3220 : ℝ)*ε + δ := by
  have ht := (OddZetaPNT.scaled_theta_div_nat_limit ε hε).const_mul (980/3220 : ℝ)
  have hh := allHigherPowerCost_rate_zero
  have hlim := ht.add hh
  have hclose := hlim.eventually (gt_mem_nhds
    (show (980/3220 : ℝ)*ε+0 < (980/3220 : ℝ)*ε+δ by linarith))
  filter_upwards [hclose, eventually_gt_atTop (0 : ℕ)] with n hnear hn
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  refine (tiny_signed_cost_le_theta_plus_higher n hn ε hε.le hlarge).trans ?_
  have heq :
      ((980*(n : ℝ))*Chebyshev.theta (ε*(n : ℝ)) + allHigherPowerCost n) / normalizer n =
        (980/3220 : ℝ)*(Chebyshev.theta (ε*(n : ℝ))/(n : ℝ)) +
          allHigherPowerCost n / (3220*(n : ℝ)^2) := by
    unfold normalizer
    field_simp [hN.ne']
    <;> ring
  rw [heq]
  exact hnear.le

/-- A uniform rate on every positively truncated small band implies the
same rate for the full band, with no separate constant for (P=0). -/
theorem small_signed_cost_rate_of_cutoffs (C : ℝ)
    (hcut : ∀ ε > 0, ε ≤ 11/20 → ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      scaledCost n ε (11/20) ≤ C+δ) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, scaledCost n 0 (11/20) ≤ C+δ := by
  intro δ hδ
  let ε : ℝ := min (11/20) (δ/4)
  have hε : 0<ε := lt_min (by norm_num) (by positivity)
  have hε' : ε≤11/20 := min_le_left _ _
  have hεδ : ε≤δ/4 := min_le_right _ _
  filter_upwards [tiny_signed_cost_rate ε hε (by linarith) (δ/4) (by positivity),
    hcut ε hε hε' (δ/4) (by positivity)] with n ht hc
  rw [scaledCost_split n 0 ε (11/20) hε.le hε' hε.le]
  linarith only [ht,hc,hεδ,hδ]

end OddZetaFour.G46.Arithmetic
