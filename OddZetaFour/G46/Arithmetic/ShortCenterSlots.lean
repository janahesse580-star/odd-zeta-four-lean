import OddZetaFour.G46.Arithmetic.ShortFiberDegree
import OddZetaFour.G46.Arithmetic.Normalization
import OddZetaFour.G46.Arithmetic.FoldedBlockSchemes
import OddZetaFour.G46.Arithmetic.FoldedSlotBounds
import OddZetaFour.G46.Arithmetic.FoldedAliasCongruences

/-! The fixed center has at most ten jet slots. A coarse bound for all
affine coordinates suffices at the center and every other short-window wall. -/

noncomputable section

open Finset Polynomial

namespace OddZetaFour.G46.Arithmetic

theorem normalization_nonneg_in_short_window (n p : ℕ) [Fact p.Prime]
    (hp2 : 2 < p) (hsq : 46*n < p^2) (hp25 : 25*n < p) :
    0 ≤ padicValRat p (normalization n) := by
  rw [normalization_first_layer n p hp2 hsq]
  have hz (b : Fin 5) : zeroLength b*n/p = 0 := by
    apply Nat.div_eq_of_lt
    have h : zeroLength b ≤ 25 := by
      rw [Padic.zone_zeroLengths]
      fin_cases b <;> decide
    exact (Nat.mul_le_mul_right n h).trans_lt hp25
  simp_rw [hz, Nat.cast_zero, Finset.sum_const_zero, mul_zero, sub_zero]
  positivity

theorem short_center_fiberDegree_le (n p : ℕ) (hp : 0 < p) (hp25 : 25*n < p)
    (hodd : Odd p) (r : Fin (p/2+1)) (hr : r.val = 0) :
    fiberDegree n p hp r ≤ 10 := by
  rw [short_fiberDegree_eq n p hp (by omega) hodd r, hr, Nat.sub_zero, Nat.sub_zero]
  simp only [Nat.zero_le, ite_true, ite_eq_right (show ¬p ≤ 23*n by omega), add_zero]
  rw [← kernelPoleOrder_eq_poleOrder]
  exact kernel_pole_order_le n _

private theorem short_wall_fiberDegree_le_twenty (n p : ℕ) (hp : 0 < p) (hp25 : 25*n < p)
    (hodd : Odd p) (r : Fin (p/2+1)) :
    fiberDegree n p hp r ≤ 20 := by
  rw [short_fiberDegree_eq n p hp (by omega) hodd r]
  have bounds (a : ℕ) : (if a ≤ 23*n then poleOrder n (center n-a) else 0) ≤ 10 := by
    split_ifs
    · rw [← kernelPoleOrder_eq_poleOrder]
      exact kernel_pole_order_le n _
    · decide
  have h₁ := bounds r.val
  have h₂ := bounds (p-r.val)
  omega

def shortWallBlockScheme (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) :
    FoldedBlockScheme n p hp r where
  shift := (r.val : ℤ)^2
  slot := fun a => -24+2*(a.val : ℚ)

theorem shortWallBlockScheme_valid (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hp2 : 2 < p) (hsq : 54*n < p^2) (hp25 : 25*n < p) (hodd : Odd p)
    (r : Fin (p/2+1)) :
    (shortWallBlockScheme n p hp r).Valid := by
  refine ⟨by simp [shortWallBlockScheme],?_⟩
  intro a b
  have hm := short_wall_fiberDegree_le_twenty n p hp hp25 hodd r
  have hβ := normalization_nonneg_in_short_window n p hp2 (by omega) hp25
  change GaussAtLeast p
    ((-24+2*(a.val : ℚ)+(-24+2*(b.val : ℚ)))/2)
    (foldedMomentBlockAt n p hp (fun _ => (r.val : ℤ)^2) r a b)
  simp only [foldedMomentBlockAt, fiberBasisAt, ← pow_add]
  have H := squareMomentOn_gauss_diagonal n p (a.val+b.val) hsq (poleFiber n p hp r)
    (fun k hk => (mem_filter.mp hk).1) ((r.val : ℤ)^2) 0 20
    (fun k hk => poleFiber_square_congruence n p k hp r hk)
    (fun k _ => Nat.cast_nonneg _)
    (fun k hk => by
      rw [(poleFiber_alias_counts n p k hp r hk).1,
        ← short_fiberDegree_eq_poleAliasMultiplicity n p hp (by omega) hodd r]
      exact_mod_cast hm)
  apply gaussAtLeast_mono H
  have hβ' : (0 : ℚ) ≤ (padicValRat p (normalization n) : ℚ) := by exact_mod_cast hβ
  push_cast
  linarith only [hβ']

/-- A single wall has at most twenty slots; each adds at most cutoff plus
thirty-four after the even-factorial column loss. -/
theorem shortWallBlockScheme_penalty_le (n p q : ℕ) (hp : 0 < p)
    (hp25 : 25*n < p) (hodd : Odd p) (r : Fin (p/2+1)) (cutoff : ℚ) :
    (shortWallBlockScheme n p hp r).penalty q cutoff ≤ 20*(max 0 cutoff+34) := by
  have hK : 140*n/p ≤ 5 := by
    have h : 140*n/p < 6 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
    omega
  have hK' : ((140*n/p : ℕ) : ℚ) ≤ 5 := by exact_mod_cast hK
  have hcount : (fiberDegree n p hp r : ℚ) ≤ 20 := by
    exact_mod_cast short_wall_fiberDegree_le_twenty n p hp hp25 hodd r
  have hC : 0 ≤ max 0 cutoff+34 := by have := le_max_left 0 cutoff; linarith
  calc
    _ ≤ ∑ a : Fin (fiberDegree n p hp r), (max 0 cutoff+34) := by
      unfold FoldedBlockScheme.penalty shortWallBlockScheme
      apply sum_le_sum
      intro a _
      apply max_le hC
      have hA : (0 : ℚ) ≤ a.val := Nat.cast_nonneg _
      have hcut := le_max_right 0 cutoff
      unfold evenFoldSlotDegree
      dsimp only
      split_ifs with hz
      · have hmin := min_le_left ((140*n/p : ℕ) : ℚ) (q : ℚ)
        linarith only [hcut,hA,hK',hmin]
      · have hmin := min_le_left (a.val : ℚ) (q : ℚ)
        linarith only [hcut,hmin]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right hcount hC

end OddZetaFour.G46.Arithmetic
