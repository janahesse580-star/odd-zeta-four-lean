import OddZetaFour.G46.Arithmetic.SmallSlotWeights

/-! The actual signed small-prime exponent is bounded by the first-layer
finite cost on the folded lattice. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

open Padic

theorem small_centerDegree_le (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (hr : r.val = 0) : fiberDegree n p hp r ≤ 10*(23*n/p+1) := by
  let S := fiberSquaredRadii n p hp r
  have hs (s : ℕ) (h : s ∈ S) : s ≤ 23*n ∧ p ∣ s := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    refine ⟨unsignedPoleRadius_le n (mem_filter.mp hk).1,?_⟩
    have h := poleFiber_centered_congruence n p k hp r hk
    rw [hr] at h
    have h0 : (center n : ℤ)-k ≡ 0 [ZMOD (p : ℤ)] := by simpa using h
    have hd := Int.modEq_iff_dvd.mp h0.symm
    rw [sub_zero] at hd
    have hAbs : ((center n : ℤ)-k).natAbs = unsignedPoleRadius n k := by
      unfold unsignedPoleRadius
      omega
    rw [← hAbs]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  have hcard : S.card ≤ 23*n/p+1 := by
    rw [← card_range (23*n/p+1)]
    apply card_le_card_of_injOn (fun s => s/p)
    · intro s h
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs s h).1))
    · intro a ha b hb h
      change a/p = b/p at h
      calc
        a = a/p*p := (Nat.div_mul_cancel (hs a ha).2).symm
        _ = b/p*p := congrArg (·*p) h
        _ = b := Nat.div_mul_cancel (hs b hb).2
  rw [fiberDegree_eq_sum]
  calc
    _ ≤ ∑ s ∈ S, (10 : ℕ) := by
      apply sum_le_sum
      intro s hs'
      rw [poleOrder_center_sub n s (by have := (hs s hs').1; unfold center; omega)]
      unfold poleMultiplicity
      calc
        _ ≤ ∑ _b : Fin 10, (1 : ℕ) := by
          apply sum_le_sum
          intro b _
          split <;> omega
        _ = _ := by norm_num
    _ = 10*S.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

private theorem nat_cast_sub_max (a b : ℕ) : ((a-b : ℕ) : ℝ) = max 0 ((a : ℝ)-b) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
    norm_num
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem small_slot_cast (B a q : ℕ) :
    max 0 ((B : ℝ)-2*((a : ℝ)-min (a : ℝ) q)) = ((B-2*(a-q) : ℕ) : ℝ) := by
  rw [nat_cast_sub_max, Nat.cast_mul, Nat.cast_ofNat, nat_cast_sub_max]
  rcases le_total a q with h | h
  · have h' : (a : ℝ) ≤ q := by exact_mod_cast h
    simp only [min_eq_left h', max_eq_left (sub_nonpos.mpr h'), sub_self, mul_zero, sub_zero]
  · have h' : (q : ℝ) ≤ a := by exact_mod_cast h
    rw [min_eq_right h', max_eq_right (sub_nonneg.mpr h')]

/-- One upper cost for an exceptional noncenter class, uniform when the
quantity `q = 140n/p` remains bounded. -/
def smallWallSlotError (q : ℕ) : ℕ := (q+1)*24+133

theorem smallSlotEnvelope_le_wall (q B : ℕ) (hB : B ≤ 24) :
    smallSlotEnvelope q B ≤ smallWallSlotError q := by
  unfold smallSlotEnvelope smallWallSlotError
  apply Nat.add_le_add (Nat.mul_le_mul_left _ hB)
  have hb := Nat.sub_le_sub_right hB 1
  have hb' := Nat.pow_le_pow_left hb 2
  exact (Nat.div_le_div_right hb').trans (by decide)

theorem smallActual_finiteEnvelope (n p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (hsq : 140*n < p^2) :
    let hp : 0 < p := by omega
    let q := 140*n/p
    signedPrimeExponent n p ≤
      ∑ r : Fin (p/2+1), if r.val = 0 then
        (fiberDegree n p hp r : ℝ)*((smallActualScore n p r.val : ℝ)+2*q)
      else (smallSlotEnvelope q (smallActualScore n p r.val) : ℝ) := by
  have hp : 0 < p := by omega
  let q := 140*n/p
  have h := signedPrimeExponent_le_actualOrdinaryHistogram n p q hp hp2 hsq 0 (by norm_num)
  have hq (i : Fin (fourRank n)) :
      max 0 (((2*i.val/p : ℕ) : ℚ)-q) = 0 := by
    apply max_eq_left
    apply sub_nonpos.mpr
    apply Nat.cast_le.mpr
    apply Nat.div_le_div_right
    have hi := i.isLt
    unfold fourRank at hi
    omega
  simp only [hq, Finset.sum_const_zero, mul_zero, zero_add, add_zero, sub_zero] at h
  apply h.trans
  push_cast
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro r _
  have hC :
      (diagonalClassCost n p (poleAliasMultiplicity n p r.val) (centeredZeroAliases n p r.val) : ℝ) =
        (smallActualScore n p r.val : ℝ) := by
    unfold smallActualScore
    have hn : 0 ≤ diagonalClassCost n p (poleAliasMultiplicity n p r.val)
        (centeredZeroAliases n p r.val) := le_max_left _ _
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  simp only [ordinaryFoldedSlotCost, Rat.cast_sub,Rat.cast_mul,
    Rat.cast_min,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_ofNat,hC]
  by_cases hz : r.val = 0
  · rw [if_pos hz]
    calc
      _ ≤ ∑ _a : Fin (fiberDegree n p hp r), ((smallActualScore n p r.val : ℝ)+2*q) := by
        apply sum_le_sum
        intro a _
        rw [evenFoldSlotDegree, if_pos hz]
        apply max_le (by positivity)
        have ha : 0 ≤ (a.val : ℝ) := Nat.cast_nonneg _
        have hm := min_le_right ((140*n/p : ℕ) : ℝ) (q : ℝ)
        linarith only [ha,hm]
      _ = _ := by simp [q, ← mul_add]
  · rw [if_neg hz]
    simp only [evenFoldSlotDegree, hz, if_false]
    simp_rw [small_slot_cast]
    rw [Fin.sum_univ_eq_sum_range
      (fun a : ℕ => ((smallActualScore n p r.val-2*(a-q) : ℕ) : ℝ))]
    exact_mod_cast smallSlotEnvelope_prefix_le q _ _ (smallActualScore_le n p hp2 (by omega) r.val)

end OddZetaFour.G46.Arithmetic
