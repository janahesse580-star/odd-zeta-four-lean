import OddZetaFour.G46.PolynomialModel
import OddZetaSix.SixGateLocal
import Mathlib.FieldTheory.Finite.Basic

/-! Integral remainder and finite-field cancellation lemmas for local residues. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

/-- If the far factor is a unit at a root, it can be inverted modulo the
corresponding local polynomial, even over a nonfield coefficient ring. -/
theorem coprime_far_linear {R : Type*} [CommRing R] (D : R[X]) (a : R)
    (ha : IsUnit (D.eval a)) : IsCoprime D (X - C a) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := X_sub_C_dvd_sub_C_eval (p := D) (a := a)
  refine ⟨C (↑u⁻¹ : R), -(C (↑u⁻¹ : R) * v), ?_⟩
  calc
    _ = C (↑u⁻¹ : R) * (D-(X-C a)*v) := by ring
    _ = C (↑u⁻¹ : R) * C (D.eval a) := by rw [← hv]; abel_nf
    _ = 1 := by rw [← C_mul, ← hu, Units.inv_mul]; simp

/-- A two-root residue polynomial exists over the same coefficient ring.
No division by the separation of the two roots is involved. -/
theorem exists_two_pole_remainder {R : Type*} [CommRing R] (A D : R[X])
    (a b : R) (ra rb : ℕ) (ha : IsUnit (D.eval a)) (hb : IsUnit (D.eval b)) :
    ∃ V W : R[X], A = D*V + ((X-C a)^ra * (X-C b)^rb)*W := by
  have hh : IsCoprime D ((X-C a)^ra * (X-C b)^rb) :=
    (coprime_far_linear D a ha).pow_right.mul_right (coprime_far_linear D b hb).pow_right
  obtain ⟨u,v,huv⟩ := hh
  refine ⟨u*A,v*A,?_⟩
  calc
    A = (u*D + v*((X-C a)^ra*(X-C b)^rb))*A := by rw [huv,one_mul]
    _ = _ := by ring

/-- The proper part of the local block can be chosen over the local ring.
Its coefficient just below the degree of the local denominator is therefore
integral; summing both simple-pole terms is the application of this fact. -/
theorem exists_proper_two_pole_remainder {R : Type*} [CommRing R] [Nontrivial R]
    (A D : R[X]) (a b : R) (ra rb : ℕ) (ha : IsUnit (D.eval a)) (hb : IsUnit (D.eval b)) :
    let M := (X-C a)^ra * (X-C b)^rb
    ∃ V W : R[X], A = D*V + M*W ∧ V.degree < M.degree := by
  let M := (X-C a)^ra * (X-C b)^rb
  have hM : M.Monic := ((monic_X_sub_C a).pow ra).mul ((monic_X_sub_C b).pow rb)
  obtain ⟨V,W,h⟩ := exists_two_pole_remainder A D a b ra rb ha hb
  change A = D*V + M*W at h
  refine ⟨V %ₘ M, D*(V /ₘ M)+W, ?_, degree_modByMonic_lt V hM⟩
  calc
    A = D*(V %ₘ M + M*(V /ₘ M)) + M*W := by rw [modByMonic_add_div]; exact h
    _ = _ := by ring

private theorem inverse_nat_mem (p : ℕ) [Fact p.Prime] (i : Fin p) :
    ((i.val : ℚ)⁻¹) ∈ sixGateIntegralRing p := by
  by_cases hz : i.val = 0
  · simp [hz, (sixGateIntegralRing p).zero_mem]
  · have hv : padicValNat p i.val = 0 :=
      padicValNat.eq_zero_of_not_dvd
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hz) i.isLt)
    have hq : (i.val : ℚ) ≠ 0 := by exact_mod_cast hz
    apply sixGateIntegralRing_inv_of_unit p _ hq
    rw [padicValRat.of_nat,hv,Nat.cast_zero]

private theorem inverse_nat_reduces (p : ℕ) [Fact p.Prime] (i : Fin p) :
    (((i.val : ℚ)⁻¹ : ℚ) : ZMod p) = (i.val : ZMod p)⁻¹ := by
  by_cases hz : i.val = 0
  · simp [hz]
  have hv : (i.val : ZMod p) ≠ 0 := by
    intro hh
    have h := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt i.isLt,ZMod.val_zero] at h
    exact hz h
  have hn : (Rat.num (i.val : ℚ) : ZMod p) ≠ 0 := by simpa using hv
  rw [Rat.cast_inv_of_ne_zero hn,Rat.cast_natCast]

private theorem finEquiv_val (p : ℕ) [NeZero p] (i : Fin p) :
    ZMod.finEquiv p i = (i.val : ZMod p) := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
    apply Fin.ext
    change i.val = (i.val : ZMod (p+1)).val
    exact (ZMod.val_natCast_of_lt i.isLt).symm

/-- Reciprocal harmonic power sum through a complete interval of residues.
For positive exponents the added zero term vanishes. -/
def harmonicInverseSum (p e : ℕ) : ℚ :=
  ∑ i : Fin p, ((i.val : ℚ)⁻¹)^e

theorem harmonicInverseSum_mem (p e : ℕ) [Fact p.Prime] :
    harmonicInverseSum p e ∈ sixGateIntegralRing p := by
  exact (sixGateIntegralRing p).sum_mem fun i _ =>
    (sixGateIntegralRing p).pow_mem (inverse_nat_mem p i) e

theorem harmonicInverseSum_mod_zero (p e : ℕ) [Fact p.Prime] (he : e < p-1) :
    (harmonicInverseSum p e : ZMod p) = 0 := by
  classical
  have hPrime : p.Prime := Fact.out
  let : NeZero p := ⟨hPrime.ne_zero⟩
  unfold harmonicInverseSum
  rw [sixGateIntegralRing_cast_sum p _ _ (fun i _ =>
    (sixGateIntegralRing p).pow_mem (inverse_nat_mem p i) e)]
  calc
    _ = ∑ i : Fin p, ((i.val : ZMod p)⁻¹)^e := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sixGateIntegralRing_cast_pow p (inverse_nat_mem p i),inverse_nat_reduces]
    _ = ∑ z : ZMod p, (z⁻¹)^e := by
      apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
      intro i
      rw [show (ZMod.finEquiv p).toEquiv i = _ from finEquiv_val p i]
    _ = ∑ z : ZMod p, z^e := by
      let invPerm : Equiv.Perm (ZMod p) := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
      exact Fintype.sum_equiv invPerm _ _ (fun _ => rfl)
    _ = 0 := FiniteField.sum_pow_lt_card_sub_one (ZMod p) e (by simpa using he)

theorem mem_prime_mul_of_reduces_zero (p : ℕ) [Fact p.Prime] (x : ℚ)
    (hx : x ∈ sixGateIntegralRing p) (hr : (x : ZMod p) = 0) :
    ∃ y : ℚ, y ∈ sixGateIntegralRing p ∧ x = (p : ℚ)*y := by
  by_cases hz : x = 0
  · exact ⟨0,(sixGateIntegralRing p).zero_mem,by simp [hz]⟩
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hv0 : padicValRat p x ≠ 0 := fun hs =>
    ((sixGateReduction_ne_zero_iff p ⟨x,hx⟩).mpr ⟨hz,hs⟩) hr
  have hv : 1 ≤ padicValRat p x := by
    have hnn : 0 ≤ padicValRat p x := hx
    omega
  refine ⟨x/(p : ℚ),?_,?_⟩
  · change 0 ≤ padicValRat p (x/(p : ℚ))
    rw [padicValRat.div hz hp0,padicValRat.self hp.one_lt]
    omega
  · field_simp

/-- The coefficients coming from the unmatched complete harmonic interval
contain an extra p. For j + 5 < p - 1 the positive-order inverse powers
are exactly those of the nonzero residues. -/
theorem harmonic_multiplier_coeff_prime_mul (p j : ℕ) [Fact p.Prime]
    (hj : j+5 < p-1) :
    ∃ y : ℚ, y ∈ sixGateIntegralRing p ∧
      2*((j+4).choose 4 : ℚ)*harmonicInverseSum p (j+5) = (p : ℚ)*y := by
  obtain ⟨q,hq,heq⟩ := mem_prime_mul_of_reduces_zero p _ (harmonicInverseSum_mem p _)
    (harmonicInverseSum_mod_zero p _ hj)
  refine ⟨2*((j+4).choose 4 : ℚ)*q,?_,?_⟩
  · exact (sixGateIntegralRing p).mul_mem
      ((sixGateIntegralRing p).mul_mem (natCast_mem _ 2) (natCast_mem _ _)) hq
  · rw [heq]
    ring

/-- A singular local functional of order D uses only the first D jets.
Once its coefficient expression has been established, its high-order terms
are exactly those of the integral remainder. -/
theorem collision_tail_of_coefficient_split (p D i j : ℕ) [Fact p.Prime]
    (F : ℚ[X]) (s x b : ℚ) (hD : 0 < D) (htail : D ≤ i+j)
    (hb : b ∈ sixGateIntegralRing p)
    (hF : x = s * (X^(i+j)*F).coeff (D-1) + (p : ℚ)^6*b) :
    ∃ y : ℚ, y ∈ sixGateIntegralRing p ∧ x = (p : ℚ)^6*y := by
  have hz : (X^(i+j) * F).coeff (D-1) = 0 := by
    rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  exact ⟨b, hb, by simpa only [hz,mul_zero,zero_add] using hF⟩

end OddZetaFour.G46.Padic

