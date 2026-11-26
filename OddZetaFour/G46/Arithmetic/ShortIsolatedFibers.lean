import OddZetaFour.G46.Arithmetic.FoldedFactorization

/-! The actual two-address fiber and residue separation in the short band. -/

noncomputable section
open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

theorem foldMod_val_of_natAbs_lt (p : ℕ) (hp : 0 < p) (x : ℤ) (hx : x.natAbs < p) :
    (foldMod p hp x).val = min x.natAbs (p-x.natAbs) := by
  by_cases hx₀ : 0 ≤ x
  · have hlt : x < (p : ℤ) := by omega
    have he := Int.emod_eq_of_lt hx₀ hlt
    by_cases h : (x%(p : ℤ)).toNat ≤ p/2
    · unfold foldMod
      dsimp only
      rw [dif_pos h]
      change (x%(p : ℤ)).toNat = _
      rw [he]
      rw [he] at h
      rw [min_eq_left (by omega)]
      omega
    · unfold foldMod
      dsimp only
      rw [dif_neg h]
      change p-(x%(p : ℤ)).toNat = _
      rw [he]
      rw [he] at h
      rw [min_eq_right (by omega)]
      omega
  · have hP : 0 ≤ x+(p : ℤ) := by omega
    have hlt : x+(p : ℤ) < (p : ℤ) := by omega
    have he : x%(p : ℤ) = x+(p : ℤ) := by
      have hadd := Int.add_emod x (p : ℤ) (p : ℤ)
      rw [Int.emod_self, add_zero, Int.emod_emod] at hadd
      rw [← hadd, Int.emod_eq_of_lt hP hlt]
    by_cases h : (x%(p : ℤ)).toNat ≤ p/2
    · unfold foldMod
      dsimp only
      rw [dif_pos h]
      change (x%(p : ℤ)).toNat = _
      rw [he]
      rw [he] at h
      rw [min_eq_right (by omega)]
      omega
    · unfold foldMod
      dsimp only
      rw [dif_neg h]
      change p-(x%(p : ℤ)).toNat = _
      rw [he]
      rw [he] at h
      rw [min_eq_left (by omega)]
      omega

theorem mem_poleFiber_short_iff (n p : ℕ) (hp : 0 < p) (hpL : 23*n < p)
    (r : Fin (p/2+1)) (k : ℕ) :
    k ∈ poleFiber n p hp r ↔ k ∈ kernelPoleSet n ∧
      (Padic.unsignedPoleRadius n k = r.val ∨ Padic.unsignedPoleRadius n k = p-r.val) := by
  rw [poleFiber, Finset.mem_filter]
  apply and_congr_right
  intro hk
  have hb := kernel_pole_address_bounds n k hk
  have ht : (Padic.centeredPole n k).natAbs < p := by
    unfold Padic.centeredPole center
    omega
  have hle : r.val ≤ p/2 := by have := r.isLt; omega
  have he : (Padic.centeredPole n k).natAbs = Padic.unsignedPoleRadius n k := by
    unfold Padic.centeredPole Padic.unsignedPoleRadius
    omega
  have hfold : foldMod p hp (Padic.centeredPole n k) = r ↔
      min (Padic.centeredPole n k).natAbs (p-(Padic.centeredPole n k).natAbs) = r.val := by
    rw [← foldMod_val_of_natAbs_lt p hp _ ht]
    exact ⟨fun h => congrArg Fin.val h, Fin.ext⟩
  rw [hfold, ← he]
  generalize (Padic.centeredPole n k).natAbs = u at *
  by_cases h : u ≤ p-u
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right (le_of_not_ge h)]
    omega

theorem short_poleFiber_pair_of_isolated (n p : ℕ) (hp : 0 < p)
    (r : Fin (p/2+1)) (hr : r.val ≤ 23*n) (hsep : 23*n < p-r.val) :
    poleFiber n p hp r = {center n-r.val, center n+r.val} := by
  have hpL : 23*n < p := by omega
  ext k
  rw [mem_poleFiber_short_iff n p hp hpL, Padic.mem_kernelPoleSet_iff]
  simp only [mem_insert, mem_singleton, Padic.unsignedPoleRadius, center] at *
  omega

/-- If the complementary radius is outside the pole width, either address
of the reflected pair is separated from every other pole modulo p. -/
theorem short_pole_separated_of_isolated (n p k : ℕ) (r : ℕ) (hr : r ≤ 23*n)
    (hsep : 23*n < p-r) (hk : k = center n-r ∨ k = center n+r) :
    ∀ a ∈ (kernelPoleSet n).erase k, ¬ (p : ℤ) ∣ (a : ℤ)-k := by
  intro a ha hd
  have ha' := kernel_pole_address_bounds n a (mem_erase.mp ha).2
  have hne := (mem_erase.mp ha).1
  have hval : ((a : ℤ)-k).natAbs < p := by
    rcases hk with rfl | rfl <;> unfold center at * <;> omega
  have hdiv : p ∣ ((a : ℤ)-k).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  exact (not_le_of_gt hval) (Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hdiv)

end OddZetaFour.G46.Arithmetic

