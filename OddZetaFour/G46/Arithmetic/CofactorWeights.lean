import OddZetaFour.G46.Arithmetic.LocalBounds
import OddZetaFour.G46.Arithmetic.KernelWeights

/-! Actual Laurent bounds including arbitrary aliases on the first p-adic layer. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

def cofactorAliasMultiplicity (n p k : ℕ) : ℤ :=
  ∑ a ∈ (kernelPoleSet n).erase k,
    if (p : ℤ) ∣ (a : ℤ)-k then (kernelPoleOrder n a : ℤ) else 0

private theorem first_layer_int_val (p : ℕ) [Fact p.Prime] (x : ℤ)
    (hx : x ≠ 0) (hsmall : x.natAbs < p^2) :
    padicValRat p (x : ℚ) = if (p : ℤ) ∣ x then 1 else 0 := by
  rw [padicValRat.of_int, padicValInt]
  split_ifs with h
  · have h₁ := one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hx)
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h))
    have h₂ : padicValNat p x.natAbs < 2 := by
      by_contra! hv
      exact (not_le_of_gt hsmall) (Nat.le_of_dvd (Int.natAbs_pos.mpr hx)
        ((padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hx)).mpr hv))
    omega
  · have hn : ¬p ∣ x.natAbs :=
      fun h' => h (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h'))
    rw [padicValNat.eq_zero_of_not_dvd hn]
    rfl

private theorem weighted_pow {p : ℕ} [Fact p.Prime] {F : ℚ[X]} {v slope : ℤ}
    (h : PolyWeighted p F v slope) (m : ℕ) :
    PolyWeighted p (F^m) ((m : ℤ)*v) slope := by
  induction m with
  | zero => simpa using polyWeighted_one p slope
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact polyWeighted_mul ih h

theorem cofactor_first_layer (n p k : ℕ) [Fact p.Prime] (hk : k ∈ kernelPoleSet n)
    (hsq : 46*n < p^2) :
    let D := taylor (-(k : ℚ)) (regularDenominator n k)
    let M := cofactorAliasMultiplicity n p k
    padicValRat p (D.coeff 0) = M ∧ PolyWeighted p D M 1 := by
  let s := (kernelPoleSet n).erase k
  let c (a : ℕ) : ℤ := (a : ℤ)-k
  let f (a : ℕ) : ℚ[X] := (X + C (c a : ℚ)) ^ kernelPoleOrder n a
  let v (a : ℕ) : ℤ := if (p : ℤ) ∣ c a then 1 else 0
  have hD : taylor (-(k : ℚ)) (regularDenominator n k) = ∏ a ∈ s, f a := by
    rw [regularDenominator_eq_erase n k hk]
    change (taylorAlgHom (-(k : ℚ))) (∏ a ∈ s, (X+C (a : ℚ))^kernelPoleOrder n a) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro a _
    simp only [map_pow, map_add, taylorAlgHom_apply, taylor_X, taylor_C, f, c]
    rw [add_assoc, ← C_add]
    congr 3
    push_cast
    ring
  have hM : (∑ a ∈ s, (kernelPoleOrder n a : ℤ)*v a) = cofactorAliasMultiplicity n p k := by
    unfold cofactorAliasMultiplicity
    apply Finset.sum_congr rfl
    intro a _
    simp only [v, c]
    split_ifs <;> simp
  have hc (a : ℕ) (ha : a ∈ s) : c a ≠ 0 ∧ (c a).natAbs < p^2 := by
    have hne := (mem_erase.mp ha).1
    have ha' := kernel_pole_address_bounds n a (mem_erase.mp ha).2
    have hk' := kernel_pole_address_bounds n k hk
    dsimp [c]
    constructor <;> omega
  have hfprod (t : Finset ℕ) (ht : t ⊆ s) :
      padicValRat p ((∏ a ∈ t, f a).coeff 0) = ∑ a ∈ t, (kernelPoleOrder n a : ℤ)*v a := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have A0 (i : ℕ) : (f i).coeff 0 = (c i : ℚ)^kernelPoleOrder n i := by
        simp [f, coeff_zero_eq_eval_zero]
      have has := ht (mem_insert_self _ _)
      have hts : t ⊆ s := fun a h => ht (mem_insert_of_mem h)
      have hn : (c a : ℚ) ≠ 0 := by exact_mod_cast (hc a has).1
      have hprodne : (∏ i ∈ t, f i).coeff 0 ≠ 0 := by
        rw [coeff_zero_eq_eval_zero, eval_prod]
        apply prod_ne_zero_iff.mpr
        intro i hi
        rw [← coeff_zero_eq_eval_zero, A0]
        exact pow_ne_zero _ (by exact_mod_cast (hc i (hts hi)).1)
      rw [prod_insert ha, sum_insert ha, mul_coeff_zero, A0,
        padicValRat.mul (pow_ne_zero _ hn) hprodne, padicValRat.pow,
        first_layer_int_val p (c a) (hc a has).1 (hc a has).2, ih hts]
  dsimp only
  rw [hD, ← hM]
  exact ⟨hfprod s Subset.rfl, polyWeighted_prod s f _ 1 fun a _ =>
    weighted_pow (polyWeighted_linear_int (c a)) _⟩

/-- The Laurent response to a pole with aliases loses exactly the
cofactor alias multiplicity in its slope-one lower bound. -/
theorem laurent_first_layer (n p k j : ℕ) [Fact p.Prime] (hk : k ∈ kernelPoleSet n)
    (hsq : 46*n < p^2) :
    ValAtLeast p
      (padicValRat p (normalization n)+(numeratorAliasCount n p (-(k : ℤ)) : ℤ)-
        cofactorAliasMultiplicity n p k-(j : ℤ))
      (localQuotient (taylor (-(k : ℚ)) (C (normalization n)*numerator n))
        (taylor (-(k : ℚ)) (regularDenominator n k)) j) := by
  obtain ⟨hval, hD⟩ := cofactor_first_layer n p k hk hsq
  have hA := (shifted_kernel_numerator_weighted n p (-(k : ℤ))).2
  simp only [Int.cast_neg, Int.cast_natCast] at hA
  have hInv : ValAtLeast p (-cofactorAliasMultiplicity n p k)
      ((taylor (-(k : ℚ)) (regularDenominator n k)).coeff 0)⁻¹ := by
    right
    rw [padicValRat.inv, hval]
  simpa only [one_mul] using localQuotient_weighted p _ _ _ _ 1 hA hD hInv j

/-- A broad cut near a frequency wall needs only a fixed bound on the
cofactor aliases. At p > n/2 there are at most 129 address quotients. -/
theorem cofactorAliasMultiplicity_le (n p k : ℕ) [Fact p.Prime] (hband : n < 2*p) :
    cofactorAliasMultiplicity n p k ≤ 1290 := by
  let t := ((kernelPoleSet n).erase k).filter (fun a : ℕ => (p : ℤ) ∣ (a : ℤ)-k)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have htmods (a : ℕ) (ha : a ∈ t) : k % p = a % p :=
    Nat.modEq_iff_dvd.mpr (mem_filter.mp ha).2
  have htcard : t.card ≤ 129 := by
    rw [← Finset.card_range 129]
    refine Finset.card_le_card_of_injOn (fun a => a/p) ?_ ?_
    · intro a ha
      have hka := kernel_pole_address_bounds n a (mem_erase.mp (mem_filter.mp ha).1).2
      change a/p ∈ range 129
      apply mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    · intro a ha b hb hab
      change a/p = b/p at hab
      have hm : a % p = b % p := (htmods a ha).symm.trans (htmods b hb)
      calc
        a = a % p + p*(a/p) := (Nat.mod_add_div a p).symm
        _ = b % p + p*(b/p) := by rw [hm, hab]
        _ = b := Nat.mod_add_div b p
  unfold cofactorAliasMultiplicity
  rw [← Finset.sum_filter]
  change (∑ a ∈ t, (kernelPoleOrder n a : ℤ)) ≤ 1290
  calc
    _ ≤ ∑ a ∈ t, (10 : ℤ) := Finset.sum_le_sum (fun a _ => by
      exact_mod_cast kernel_pole_order_le n a)
    _ = (t.card : ℤ)*10 := by simp
    _ ≤ 1290 := by exact_mod_cast (show t.card * 10 ≤ 1290 by omega)

end OddZetaFour.G46.Arithmetic
