import OddZetaFour.G46.Arithmetic.SignedPrimeSums
import MainlineH158ContentRates

/-! Weighted-prime summation and fixed wall errors for the G46 normalization. -/

noncomputable section

open Filter Finset
open scoped Topology Interval

namespace OddZetaFour.G46.Arithmetic

/-- Primes in the half-open interval of scaled radii `(a,b]`. -/
def scaledPrimes (n : ℕ) (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b * n⌋₊).filter (fun p : ℕ => a * n < (p : ℝ))

def scaledCost (n : ℕ) (a b : ℝ) : ℝ :=
  (∑ p ∈ scaledPrimes n a b, signedPrimeExponent n p * Real.log (p : ℝ)) /
    normalizer n

theorem normalizer_pos (n : ℕ) (hn : 0 < n) : 0 < normalizer n := by
  have : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold normalizer
  positivity

theorem scaledCost_eq_pnt (n : ℕ) (a b : ℝ) :
    scaledCost n a b = OddZetaPNT.primeBandCost signedPrimeExponent n a b / 3220 := by
  unfold scaledCost scaledPrimes normalizer OddZetaPNT.primeBandCost
  rw [div_div, mul_comm ((n : ℝ)^2)]

/-- A signed continuous majorant on a half-open band has its usual PNT
rate. A fixed upward rounding error in each prime exponent vanishes. -/
theorem scaledCost_rate_of_majorant (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) (C : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ p ∈ scaledPrimes n a b,
      signedPrimeExponent n p ≤ (n : ℝ) * f ((p : ℝ) / n) + C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n a b ≤ (∫ x in a..b, f x) / 3220 + δ := by
  let w : ℕ → ℕ → ℝ := fun n p => (n : ℝ) * f ((p : ℝ) / n) + C
  have ht : Tendsto (fun n => OddZetaPNT.primeBandCost w n a b / 3220)
      atTop (nhds ((∫ x in a..b, f x) / 3220)) := by
    apply Tendsto.div_const
    apply OddZetaPNT.primeBandCost_bounded_perturbation_limit w f a b |C| _
      ha hab (OddZetaPNT.primeWeightedInterval_continuous_limit f a b ha hab hf)
    filter_upwards with n p _
    dsimp [w]
    rw [add_sub_cancel_left]
  have hnear := ht.eventually (gt_mem_nhds (lt_add_of_pos_right
    ((∫ x in a..b, f x) / 3220) hδ))
  filter_upwards [h, hnear] with n hn hlt
  rw [scaledCost_eq_pnt]
  refine le_trans ?_ (le_of_lt hlt)
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 3220)
  unfold OddZetaPNT.primeBandCost
  apply div_le_div_of_nonneg_right _ (sq_nonneg (n : ℝ))
  apply sum_le_sum
  intro p hp
  have hpp := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  exact mul_le_mul_of_nonneg_right (hn p hp)
    (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))

theorem mem_scaledPrimes {n p : ℕ} {a b : ℝ} (hb : 0 ≤ b) :
    p ∈ scaledPrimes n a b ↔ p.Prime ∧ a * n < (p : ℝ) ∧ (p : ℝ) ≤ b * n := by
  have hf : p ≤ ⌊b * (n : ℝ)⌋₊ ↔ (p : ℝ) ≤ b * n :=
    Nat.le_floor_iff (mul_nonneg hb (Nat.cast_nonneg n))
  simp only [scaledPrimes, mem_filter, Nat.mem_primesLE, hf]
  tauto

theorem scaledPrimes_disjoint (n : ℕ) (a b c : ℝ) (hb : 0 ≤ b) :
    Disjoint (scaledPrimes n a b) (scaledPrimes n b c) := by
  rw [disjoint_left]
  intro p hp hq
  exact (not_lt_of_ge ((mem_scaledPrimes hb).mp hp).2.2) (mem_filter.mp hq).2

theorem scaledCost_split (n : ℕ) (a b c : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hab : a ≤ b) :
    scaledCost n a c = scaledCost n a b + scaledCost n b c := by
  classical
  have hc : 0 ≤ c := hb.trans hbc
  have h₁ : a * (n : ℝ) ≤ b * n := mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n)
  have h₂ : b * (n : ℝ) ≤ c * n := mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg n)
  have hsets : scaledPrimes n a c = scaledPrimes n a b ∪ scaledPrimes n b c := by
    ext p
    simp only [mem_union, mem_scaledPrimes hb, mem_scaledPrimes hc]
    constructor
    · rintro ⟨hp, ha, hcp⟩
      by_cases hbp : (p : ℝ) ≤ b*n
      · exact Or.inl ⟨hp, ha, hbp⟩
      · exact Or.inr ⟨hp, lt_of_not_ge hbp, hcp⟩
    · rintro (⟨hp, ha, hbp⟩ | ⟨hp, hbp, hcp⟩)
      · exact ⟨hp, ha, hbp.trans h₂⟩
      · exact ⟨hp, h₁.trans_lt hbp, hcp⟩
  unfold scaledCost
  rw [hsets, Finset.sum_union (scaledPrimes_disjoint n a b c hb), add_div]

/-- A wall at an exact scaled address contributes at most one prime. -/
theorem scaledWallPrimes_card_le (walls : Finset ℝ) (S : Finset ℕ) (n : ℕ) :
    (S.filter (fun p : ℕ => ∃ x ∈ walls, (p : ℝ) = x * n)).card ≤ walls.card := by
  classical
  calc
    _ ≤ (walls.image (fun x : ℝ => ⌊x * (n : ℝ)⌋₊)).card := by
      apply card_le_card
      intro p hp
      obtain ⟨x, hx, hxp⟩ := (mem_filter.mp hp).2
      exact mem_image.mpr ⟨x, hx, by rw [← hxp, Nat.floor_natCast]⟩
    _ ≤ walls.card := card_image_le

/-- Quantitative cost of finitely many exceptional primes once an actual
per-prime coarse bound has been established. -/
theorem exceptionalCost_le (E : Finset ℕ) (n M : ℕ) (K B : ℝ)
    (hcard : E.card ≤ M) (hC : 0 ≤ K * (n : ℝ) * Real.log (B * n))
    (h : ∀ p ∈ E, primeExponent n p * Real.log (p : ℝ) ≤
      K * (n : ℝ) * Real.log (B * n)) :
    ∑ p ∈ E, primeExponent n p * Real.log (p : ℝ) ≤
      (M : ℝ) * (K * (n : ℝ) * Real.log (B * n)) := by
  calc
    _ ≤ ∑ _p ∈ E, K * (n : ℝ) * Real.log (B * n) := sum_le_sum h
    _ = (E.card : ℝ) * (K * (n : ℝ) * Real.log (B * n)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

theorem log_scaled_div_nat_tendsto_zero (B : ℝ) (hB : 0 < B) :
    Tendsto (fun n : ℕ => Real.log (B * (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
  have hscale : Tendsto (fun n : ℕ => B * (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hB tendsto_natCast_atTop_atTop
  have h0 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hscale).const_mul B
  simp only [mul_zero, Function.comp_apply, id_eq] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hB.ne', hnR]

theorem exceptionalCost_rate_zero (E : ℕ → Finset ℕ) (M : ℕ) (K B : ℝ)
    (hB : 0 < B) (hK : 0 ≤ K)
    (hcard : ∀ᶠ n : ℕ in atTop, (E n).card ≤ M)
    (hprime : ∀ n p, p ∈ E n → p.Prime)
    (h : ∀ᶠ n : ℕ in atTop, ∀ p ∈ E n,
      primeExponent n p * Real.log (p : ℝ) ≤ K * (n : ℝ) * Real.log (B * n)) :
    Tendsto (fun n : ℕ =>
      (∑ p ∈ E n, primeExponent n p * Real.log (p : ℝ)) / normalizer n) atTop (nhds 0) := by
  have hlog := (log_scaled_div_nat_tendsto_zero B hB).const_mul (M * K / 3220)
  simp only [mul_zero] at hlog
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards with n
    have hn : 0 ≤ normalizer n := by unfold normalizer; positivity
    refine div_nonneg (sum_nonneg fun p hp => ?_) hn
    exact mul_nonneg (primeExponent_nonneg n p)
      (Real.log_nonneg (by exact_mod_cast (hprime n p hp).one_lt.le))
  · filter_upwards [hcard, h, eventually_gt_atTop (0 : ℕ),
      eventually_ge_atTop ⌈B⁻¹⌉₊] with n hcard hn hpos hsize
    have hnR : (0 : ℝ) < n := by exact_mod_cast hpos
    have hsize' : B⁻¹ ≤ (n : ℝ) := (Nat.le_ceil (B⁻¹)).trans (by exact_mod_cast hsize)
    have hlog0 : 0 ≤ Real.log (B * (n : ℝ)) :=
      Real.log_nonneg (by simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hB).mp hsize')
    have hs := exceptionalCost_le (E n) n M K B hcard
      (mul_nonneg (mul_nonneg hK hnR.le) hlog0) hn
    refine (div_le_div_of_nonneg_right hs (normalizer_pos n hpos).le).trans (le_of_eq ?_)
    unfold normalizer
    field_simp [hnR.ne']

end OddZetaFour.G46.Arithmetic

