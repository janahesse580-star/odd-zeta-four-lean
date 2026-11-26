import OddZetaFour.G46.Arithmetic.FoldedFactorization

/-! With p strictly above the pole width, fibers are exactly reflected pairs. -/

noncomputable section
open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem foldMod_small_abs (p : ℕ) (hp : 0 < p) (x : ℤ)
    (hx : 2*x.natAbs < p) : (foldMod p hp x).val = x.natAbs := by
  by_cases hx₀ : 0 ≤ x
  · have hlt : x < (p : ℤ) := by omega
    have he := Int.emod_eq_of_lt hx₀ hlt
    have hle : (x%(p : ℤ)).toNat ≤ p/2 := by rw [he]; omega
    unfold foldMod
    dsimp only
    rw [dif_pos hle]
    dsimp only
    rw [he]
    omega
  · have hP : 0 ≤ x+(p : ℤ) := by omega
    have hlt : x+(p : ℤ) < (p : ℤ) := by omega
    have he : x%(p : ℤ) = x+(p : ℤ) := by
      have hadd := Int.add_emod x (p : ℤ) (p : ℤ)
      rw [Int.emod_self, add_zero, Int.emod_emod] at hadd
      rw [← hadd, Int.emod_eq_of_lt hP hlt]
    have hle : ¬(x%(p : ℤ)).toNat ≤ p/2 := by rw [he]; omega
    unfold foldMod
    dsimp only
    rw [dif_neg hle]
    dsimp only
    rw [he]
    omega

theorem mem_poleFiber_high_iff (n p : ℕ) (hp : 0 < p) (hpL : 46*n < p)
    (r : Fin (p/2+1)) (k : ℕ) :
    k ∈ poleFiber n p hp r ↔ k ∈ kernelPoleSet n ∧ Padic.unsignedPoleRadius n k = r.val := by
  rw [poleFiber, Finset.mem_filter]
  apply and_congr_right
  intro hk
  have hb := kernel_pole_address_bounds n k hk
  have ht : 2*(Padic.centeredPole n k).natAbs < p := by
    unfold Padic.centeredPole center
    omega
  have he : (Padic.centeredPole n k).natAbs = Padic.unsignedPoleRadius n k := by
    unfold Padic.centeredPole Padic.unsignedPoleRadius
    omega
  rw [← he, ← foldMod_small_abs p hp _ ht]
  exact ⟨fun h => congrArg Fin.val h, Fin.ext⟩

theorem high_poleFiber_pair (n p : ℕ) (hp : 0 < p) (hpL : 46*n < p)
    (r : Fin (p/2+1)) (hr : r.val ≤ 23*n) :
    poleFiber n p hp r = {center n-r.val, center n+r.val} := by
  ext k
  rw [mem_poleFiber_high_iff n p hp hpL, Padic.mem_kernelPoleSet_iff]
  simp only [mem_insert, mem_singleton, Padic.unsignedPoleRadius, center] at *
  omega

end OddZetaFour.G46.Arithmetic
