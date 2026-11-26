import OddZetaFour.G46.Arithmetic.ShortSlotModels
import OddZetaFour.G46.Arithmetic.Normalization

/-! Uniform wall charge for both witnesses, including the class fixed by
reflection. The basis penalty here uses the actual even-fold degree. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

def shortAlternativeSlot (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) (split : Bool)
    (a : ℕ) : ℤ :=
  if split && decide (shortCanSplit n p r) then shortSplitSlot n p hp r a
  else shortPlainSlot n p hp r a

theorem shortAlternativeScheme_slot (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (split : Bool) (a : Fin (fiberDegree n p hp r)) :
    (shortAlternativeScheme n p hp r split).slot a = (shortAlternativeSlot n p hp r split a : ℚ) := by
  unfold shortAlternativeScheme shortAlternativeSlot
  split_ifs <;> rfl

def shortIntegerPenalty (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (q : ℕ) (cutoff : ℤ) (s : ℕ → ℤ) : ℤ :=
  ∑ a : Fin (fiberDegree n p hp r), max 0 (cutoff-s a+
    2*((min (evenFoldSlotDegree n p hp ⟨r,a⟩) q : ℕ) : ℤ))

def shortActualPenalty (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) (q : ℕ)
    (cutoff : ℤ) (split : Bool) : ℤ :=
  min (shortIntegerPenalty n p hp r q cutoff (shortPlainSlot n p hp r))
    (shortIntegerPenalty n p hp r q cutoff (shortAlternativeSlot n p hp r split))

theorem shortActualPenalty_cast (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) (q : ℕ)
    (cutoff : ℤ) (split : Bool) :
    (shortActualPenalty n p hp r q cutoff split : ℚ) =
      min ((shortPlainScheme n p hp r).penalty q cutoff)
        ((shortAlternativeScheme n p hp r split).penalty q cutoff) := by
  have cast_sum (slot : ℕ → ℤ) (D : FoldedBlockScheme n p hp r)
      (hD : ∀ a : Fin (fiberDegree n p hp r), D.slot a = (slot a : ℚ)) :
      (shortIntegerPenalty n p hp r q cutoff slot : ℚ) = D.penalty q cutoff := by
    unfold shortIntegerPenalty FoldedBlockScheme.penalty
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro a _
    rw [hD a]
    push_cast
    congr 1
    ring
  rw [shortActualPenalty,Int.cast_min,
    cast_sum (shortPlainSlot n p hp r) (shortPlainScheme n p hp r) (fun _ => rfl),
    cast_sum _ _ (shortAlternativeScheme_slot n p hp r split)]

theorem short_fiberDegree_le_twenty (n p : ℕ) (hp : 0 < p) (hL : 23*n < p) (hodd : Odd p)
    (r : Fin (p/2+1)) : fiberDegree n p hp r ≤ 20 := by
  rw [short_fiberDegree_eq n p hp hL hodd r]
  have h (s : ℕ) : (if s ≤ 23*n then poleOrder n (center n-s) else 0) ≤ 10 := by
    split_ifs
    · rw [← kernelPoleOrder_eq_poleOrder]
      exact kernel_pole_order_le n _
    · omega
  exact add_le_add (h r.val) (h (p-r.val))

theorem shortNormalization_nonneg (n p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (hp25 : 25*n < p) (hsq : 46*n < p^2) :
    0 ≤ padicValRat p (normalization n) := by
  rw [normalization_first_layer n p hp2 hsq]
  have h (b : Fin 5) : zeroLength b*n/p = 0 := by
    apply Nat.div_eq_of_lt
    have hlen : zeroLength b ≤ 25 := by
      fin_cases b <;> decide +kernel
    exact (Nat.mul_le_mul_right n hlen).trans_lt hp25
  simp only [h,Nat.cast_zero,sum_const_zero,mul_zero,sub_zero]
  exact sum_nonneg (fun b _ => Int.natCast_nonneg _)

def shortWallPenalty (q : ℕ) (cutoff : ℤ) : ℤ :=
  20*(max 0 cutoff+24+2*(q:ℤ))

theorem shortWallPenalty_nonneg (q : ℕ) (cutoff : ℤ) : 0 ≤ shortWallPenalty q cutoff := by
  unfold shortWallPenalty
  have := le_max_left (0:ℤ) cutoff
  omega

/-- A single bound serves all wall radii including the central class. -/
theorem shortActualPenalty_le_wallPenalty (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hp2 : 2 < p) (hp25 : 25*n < p) (hsq : 46*n < p^2) (hodd : Odd p)
    (r : Fin (p/2+1)) (q : ℕ) (cutoff : ℤ) (split : Bool) :
    shortActualPenalty n p hp r q cutoff split ≤ shortWallPenalty q cutoff := by
  let m := fiberDegree n p hp r
  have hm : m ≤ 20 := short_fiberDegree_le_twenty n p hp (by omega) hodd r
  have hβ := shortNormalization_nonneg n p hp2 hp25 hsq
  have hz : 0 ≤ centeredZeroAliases n p r.val := Int.natCast_nonneg _
  have hs (a : ℕ) : -24 ≤ shortPlainSlot n p hp r a := by
    unfold shortPlainSlot shortPlainFloor
    change -24 ≤ ite _ (ite ((m:ℤ)-1 ≤ _) _ _) _
    split_ifs <;> omega
  let M := max 0 cutoff+24+2*(q:ℤ)
  have hM : 0 ≤ M := by dsimp [M]; omega
  have h₁ : shortIntegerPenalty n p hp r q cutoff (shortPlainSlot n p hp r) ≤ (m:ℤ)*M := by
    unfold shortIntegerPenalty
    calc
      _ ≤ ∑ _ : Fin m, M := by
        apply sum_le_sum
        intro a _
        have hq : min (evenFoldSlotDegree n p hp ⟨r,a⟩) q ≤ q := min_le_right _ _
        have hq' : ((min (evenFoldSlotDegree n p hp ⟨r,a⟩) q : ℕ) : ℤ) ≤ q := by
          exact_mod_cast hq
        have hcut : cutoff ≤ max 0 cutoff := le_max_right _ _
        exact max_le hM (by dsimp [M]; linarith only [hs a.val,hq',hcut])
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  refine (min_le_left _ _).trans (h₁.trans ?_)
  apply mul_le_mul_of_nonneg_right _ hM
  exact_mod_cast hm

end OddZetaFour.G46.Arithmetic
