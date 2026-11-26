import OddZetaFour.G46.Arithmetic.ShortIsolatedFibers
import OddZetaFour.G46.Arithmetic.PoleAliasCounts

/-! The degree of each short-window folded block is the sum of the
multiplicities at the two complementary physical radii. -/

noncomputable section
open Finset

namespace OddZetaFour.G46.Arithmetic

theorem short_fiberSquaredRadii_eq (n p : ℕ) (hp : 0 < p) (hpL : 23*n < p)
    (r : Fin (p/2+1)) :
    fiberSquaredRadii n p hp r = ({r.val,p-r.val} : Finset ℕ).filter (· ≤ 23*n) := by
  ext s
  rw [fiberSquaredRadii, mem_image, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨hmem, hs⟩ := (mem_poleFiber_short_iff n p hp hpL r k).mp hk
    refine ⟨hs,?_⟩
    have hb := kernel_pole_address_bounds n k hmem
    unfold Padic.unsignedPoleRadius center
    omega
  · rintro ⟨hs,hbound⟩
    have he : Padic.unsignedPoleRadius n (center n-s) = s := by
      unfold Padic.unsignedPoleRadius center
      omega
    refine ⟨center n-s,(mem_poleFiber_short_iff n p hp hpL r _).mpr ⟨?_,?_⟩,he⟩
    · rw [Padic.mem_kernelPoleSet_iff]
      unfold center
      omega
    · rw [he]
      exact hs

theorem short_fiberDegree_eq (n p : ℕ) (hp : 0 < p) (hpL : 23*n < p)
    (hpOdd : Odd p) (r : Fin (p/2+1)) :
    fiberDegree n p hp r =
      (if r.val ≤ 23*n then poleOrder n (center n-r.val) else 0) +
        (if p-r.val ≤ 23*n then poleOrder n (center n-(p-r.val)) else 0) := by
  have hne : r.val ≠ p-r.val := by
    obtain ⟨a,ha⟩ := hpOdd
    have hr := r.isLt
    omega
  rw [fiberDegree_eq_sum, short_fiberSquaredRadii_eq n p hp hpL r, Finset.sum_filter,
    Finset.sum_insert (by simpa only [mem_singleton] using hne), Finset.sum_singleton]

private theorem hits_closed_eq_short_flags (p R t : ℕ) (hp : 0 < p)
    (hR : R < p) (ht : t ≤ p/2) :
    Certificate.hits (-(R : ℤ)-1) R t p = (if t ≤ R then 1 else 0) +
      (if p-t ≤ R then 1 else 0) := by
  have hpZ : 0 < (p : ℤ) := by exact_mod_cast hp
  have htop : ((R : ℤ)-t)/(p : ℤ) = if t ≤ R then 0 else -1 := by
    split_ifs with h
    · apply (Int.ediv_eq_iff_of_pos hpZ).mpr
      simp only [zero_mul, zero_add, one_mul]
      omega
    · apply (Int.ediv_eq_iff_of_pos hpZ).mpr
      simp only [neg_mul, one_mul, neg_add_cancel, zero_mul]
      omega
  have hbot : (-(R : ℤ)-1-t)/(p : ℤ) = if p-t ≤ R then -2 else -1 := by
    split_ifs with h
    · apply (Int.ediv_eq_iff_of_pos hpZ).mpr
      omega
    · apply (Int.ediv_eq_iff_of_pos hpZ).mpr
      omega
  unfold Certificate.hits
  rw [htop, hbot]
  split_ifs <;> omega

theorem short_fiberDegree_eq_poleAliasMultiplicity (n p : ℕ) (hp : 0 < p)
    (hpL : 23*n < p) (hpOdd : Odd p) (r : Fin (p/2+1)) :
    (fiberDegree n p hp r : ℤ) = poleAliasMultiplicity n p r.val := by
  have hr : r.val ≤ p/2 := by have := r.isLt; omega
  have hM (s : ℕ) : (if s ≤ 23*n then poleOrder n (center n-s) else 0) =
      Padic.poleMultiplicity n s := by
    split_ifs with hs
    · exact Padic.poleOrder_center_sub n s (by unfold center; omega)
    · unfold Padic.poleMultiplicity
      symm
      apply sum_eq_zero
      intro b _
      have hR : Padic.poleRadius n b ≤ 23*n :=
        Nat.mul_le_mul_right n (Nat.sub_le ..)
      simp only [if_neg (by omega : ¬s ≤ Padic.poleRadius n b)]
  rw [short_fiberDegree_eq n p hp hpL hpOdd r, hM, hM, poleAliasMultiplicity_eq_hits n p hp]
  unfold Padic.poleMultiplicity
  push_cast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have hR : Padic.poleRadius n b < p :=
    (Nat.mul_le_mul_right n (Nat.sub_le 23 (offsets b))).trans_lt hpL
  rw [hits_closed_eq_short_flags p _ _ hp hR hr]


end OddZetaFour.G46.Arithmetic
