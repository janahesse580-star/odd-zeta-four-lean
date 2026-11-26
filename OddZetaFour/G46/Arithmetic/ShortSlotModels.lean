import OddZetaFour.G46.Arithmetic.FoldedBlockSchemes
import OddZetaFour.G46.Arithmetic.FoldedAliasCongruences
import OddZetaFour.G46.Arithmetic.IsolatedFoldedTrim
import OddZetaFour.G46.Arithmetic.ShortFiberDegree
import OddZetaFour.G46.Arithmetic.ShortZeroCounts

/-! Integer slot floors for the two local descriptions in the short-window
certificate. Both estimates apply to the actual affine moment blocks. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Finset Polynomial OddZetaSix

def shortRegular (n p : ℕ) (r : Fin (p/2+1)) : Prop :=
  31*n+r.val < p

instance (n p : ℕ) (r : Fin (p/2+1)) : Decidable (shortRegular n p r) :=
  inferInstanceAs (Decidable (31*n+r.val < p))

def shortPlainFloor (β z m : ℤ) (reg : Bool) (a : ℕ) : ℤ :=
  if reg then if m-1 ≤ z then β+z-m+1+2*(a:ℤ) else β
  else β+z-m-4+2*(a:ℤ)

def shortPlainSlot (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) (a : ℕ) : ℤ :=
  shortPlainFloor (padicValRat p (normalization n)) (centeredZeroAliases n p r.val)
    (fiberDegree n p hp r) (decide (shortRegular n p r)) a

def shortPlainScheme (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) : FoldedBlockScheme n p hp r :=
  ⟨(r.val : ℤ)^2, fun a => shortPlainSlot n p hp r a.val⟩

theorem short_poleFiber_of_unaliased (n p : ℕ) (hp : 0 < p) (hpL : 23*n < p)
    (r : Fin (p/2+1)) (hiso : 23*n < p-r.val) {k : ℕ} (hk : k ∈ poleFiber n p hp r) :
    r.val ≤ 23*n ∧ (k = center n-r.val ∨ k = center n+r.val) := by
  obtain ⟨hm,hk⟩ := (mem_poleFiber_short_iff n p hp hpL r k).mp hk
  obtain ⟨hl,hu⟩ := kernel_pole_address_bounds n k hm
  unfold Padic.unsignedPoleRadius center at *
  omega

theorem shortPlainScheme_valid (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hpL : 23*n < p) (hsq : 54*n < p^2) (hodd : Odd p)
    (r : Fin (p/2+1)) :
    (shortPlainScheme n p hp r).Valid := by
  let m := fiberDegree n p hp r
  let F := fun a : ℕ => (X-C (((r.val : ℤ)^2 : ℤ) : ℚ))^a
  refine ⟨?_, ?_⟩
  · change (p : ℤ) ∣ (r.val : ℤ)^2-(r.val : ℤ)^2
    rw [sub_self]
    exact dvd_zero _
  intro a b
  have hdegree := short_fiberDegree_eq_poleAliasMultiplicity n p hp hpL hodd r
  have hM (k) (hk : k ∈ poleFiber n p hp r) :
      cofactorAliasMultiplicity n p k+(poleOrder n k : ℤ) = m :=
    (poleFiber_alias_counts n p k hp r hk).1.trans hdegree.symm
  have hz (k) (hk : k ∈ poleFiber n p hp r) :
      centeredZeroAliases n p r.val = (numeratorAliasCount n p (-(k : ℤ)) : ℤ) :=
    (poleFiber_alias_counts n p k hp r hk).2.symm
  have hS : poleFiber n p hp r ⊆ kernelPoleSet n := fun _ hk => (mem_filter.mp hk).1
  have hm (k) (hk : k ∈ poleFiber n p hp r) :
      (poleOrder n k : ℤ) ≤ m := by
    rw [← hM k hk, le_add_iff_nonneg_left]
    unfold cofactorAliasMultiplicity
    exact sum_nonneg (fun u _ => by split_ifs <;> positivity)
  have hb :
      foldedMomentBlockAt n p hp (fun _ => (shortPlainScheme n p hp r).shift) r a b =
      squareMomentOn n (poleFiber n p hp r) (F (a.val+b.val)) := by
    simp only [foldedMomentBlockAt, fiberBasisAt, shortPlainScheme, F, pow_add]
  rw [hb]
  by_cases hreg : shortRegular n p r
  · have hreg' := hreg
    unfold shortRegular at hreg'
    have hiso : 23*n < p-r.val := by omega
    have hh : ∀ k ∈ poleFiber n p hp r, k-10*n-1 < p := by
      intro k hk
      have h := (short_poleFiber_of_unaliased n p hp hpL r hiso hk).2
      unfold center at h
      omega
    have hsep : ∀ k ∈ poleFiber n p hp r, cofactorAliasMultiplicity n p k = 0 := by
      intro k hk
      obtain ⟨hr,hk'⟩ := short_poleFiber_of_unaliased n p hp hpL r hiso hk
      exact cofactorAliasMultiplicity_zero_of_separated n p k
        (short_pole_separated_of_isolated n p k r.val hr hiso hk')
    have H := squareMomentOn_gauss_regular n p (a.val+b.val) (by omega)
      (poleFiber n p hp r) hS ((r.val : ℤ)^2) (centeredZeroAliases n p r.val) m
      hsep hh (fun k hk => poleFiber_square_congruence n p k hp r hk)
      (fun k hk => (hz k hk).le) hm
    simp only [shortPlainScheme, shortPlainSlot, decide_eq_true hreg, shortPlainFloor, if_true]
    split_ifs with h
    · convert H.2 using 1
      push_cast
      ring
    · convert H.1 using 1
      ring
  · have H := squareMomentOn_gauss_diagonal n p (a.val+b.val) hsq
      (poleFiber n p hp r) hS ((r.val : ℤ)^2) (centeredZeroAliases n p r.val) m
      (fun k hk => poleFiber_square_congruence n p k hp r hk)
      (fun k hk => (hz k hk).le) (fun k hk => (hM k hk).le)
    simp only [shortPlainScheme, shortPlainSlot, decide_eq_false hreg, shortPlainFloor, Bool.false_eq_true, if_false]
    convert H using 1
    push_cast
    ring

def shortCanSplit (n p : ℕ) (r : Fin (p/2+1)) : Prop :=
  0 < r.val ∧ r.val ≤ 23*n ∧ 23*n < p-r.val ∧ 31*n < p ∧ ¬shortRegular n p r

instance (n p : ℕ) (r : Fin (p/2+1)) : Decidable (shortCanSplit n p r) :=
  inferInstanceAs (Decidable (0 < r.val ∧ r.val ≤ 23*n ∧ 23*n < p-r.val ∧ 31*n < p ∧
    ¬shortRegular n p r))

def shortSplitSlot (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) (a : ℕ) : ℤ :=
  let k := center n-r.val
  let t : ℤ := -(p : ℤ)-k
  truncatedIsolatedSlot (fiberDegree n p hp r) (kernelEvalZeroCount n t) a
    (padicValRat p (normalization n)) (centeredZeroAliases n p r.val)

def shortAlternativeScheme (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) (split : Bool) :
    FoldedBlockScheme n p hp r :=
  if split && decide (shortCanSplit n p r) then
    ⟨highFiberShift p r, fun a => shortSplitSlot n p hp r a.val⟩
  else shortPlainScheme n p hp r

theorem shortAlternativeScheme_valid (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hpL : 23*n < p) (hsq : 54*n < p^2) (hodd : Odd p)
    (r : Fin (p/2+1)) (split : Bool) :
    (shortAlternativeScheme n p hp r split).Valid := by
  unfold shortAlternativeScheme
  split_ifs with h
  · have h' : split = true ∧ decide (shortCanSplit n p r) = true := by
      simpa only [Bool.and_eq_true] using h
    have hc : shortCanSplit n p r := of_decide_eq_true h'.2
    obtain ⟨hr0,hr,hiso,h31,_⟩ := hc
    constructor
    · change (p : ℤ) ∣ highFiberShift p r-(r.val : ℤ)^2
      refine ⟨(p : ℤ)-2*r.val,?_⟩
      unfold highFiberShift
      ring
    · intro a b
      change GaussAtLeast p _ (foldedMomentBlockAt n p hp (highFiberShift p) r a b)
      have hm := short_fiberDegree_eq n p hp hpL hodd r
      rw [if_pos hr, if_neg (not_le.mpr hiso),add_zero] at hm
      have hsub : r.val ≤ center n := by unfold center; omega
      have hz : (numeratorAliasCount n p (-(p : ℤ)-(center n-r.val : ℕ)) : ℤ) =
          centeredZeroAliases n p r.val := by
        let x : ℤ := (r.val : ℤ)-p
        have hx : x ≡ (r.val : ℤ) [ZMOD (p : ℤ)] := by
          apply Int.modEq_iff_dvd.mpr
          change (p : ℤ) ∣ (r.val : ℤ)-((r.val : ℤ)-p)
          rw [show (r.val : ℤ)-((r.val : ℤ)-p) = p by ring]
        rw [← centeredZeroAliases_modEq n p hp hx]
        unfold centeredZeroAliases x
        rw [Nat.cast_sub hsub]
        ring_nf
      have H := short_foldedMomentBlock_slot_bound_of_isolated n p hp h31 (by omega)
        r hr hr0 hiso a b
      dsimp only at H
      rw [hz] at H
      simpa only [shortSplitSlot, hm, Int.cast_add] using H
  · exact shortPlainScheme_valid n p hp hpL hsq hodd r

end OddZetaFour.G46.Arithmetic
