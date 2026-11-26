import OddZetaFour.G46.Padic.Stage2B.IsolatedNormalized
import OddZetaSix.SixFolded

/-! Weighted Laurent coefficients and the local support lines for G46 arithmetic. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

/-- Division preserves the common slope after subtracting the valuation of
the denominator's constant coefficient. -/
theorem localQuotient_weighted (p : ℕ) [Fact p.Prime] (A D : ℚ[X]) (v u slope : ℤ)
    (hA : PolyWeighted p A v slope) (hD : PolyWeighted p D u slope)
    (hDinv : ValAtLeast p (-u) (D.coeff 0)⁻¹) (j : ℕ) :
    ValAtLeast p (v-u-slope*(j : ℤ)) (localQuotient A D j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [localQuotient.eq_def, div_eq_mul_inv]
    have hsum : ValAtLeast p (v-slope*(j : ℤ))
        (∑ i : Fin j, D.coeff (j-i.val) * localQuotient A D i.val) := by
      apply valAtLeast_sum
      intro i _
      have h := valAtLeast_mul (hD (j-i.val)) (ih i.val i.isLt)
      rw [Nat.cast_sub i.isLt.le] at h
      convert h using 1 <;> ring
    have h := valAtLeast_mul (valAtLeast_sub (hA j) hsum) hDinv
    convert h using 1 <;> ring

/-- The coordinates of a regular isolated entry are finite Laurent tails
against locally integral harmonic or ζ multipliers. -/
def regularIsolatedWeight (m a b : ℕ) (u w : ℕ → ℚ) : ℚ :=
  ∑ ℓ ∈ Icc 1 (m-(a+b)), w ℓ * u (m-ℓ-a-b)

theorem regular_isolated_baseline (p : ℕ) [Fact p.Prime] (m a b : ℕ) (β : ℤ)
    (u w : ℕ → ℚ) (hu : ∀ j : ℕ, ValAtLeast p β (u j))
    (hw : ∀ ℓ, ValAtLeast p 0 (w ℓ)) :
    ValAtLeast p β (regularIsolatedWeight m a b u w) := by
  unfold regularIsolatedWeight
  apply valAtLeast_sum
  intro ℓ _
  simpa only [zero_add] using valAtLeast_mul (hw ℓ) (hu (m-ℓ-a-b))

/-- The indexing of the Laurent tail yields the positive support line
when the number of numerator aliases reaches the pole order minus one. -/
theorem regular_isolated_support_line (p : ℕ) [Fact p.Prime] (m a b : ℕ) (β z : ℤ)
    (u w : ℕ → ℚ) (hu : ∀ j : ℕ, ValAtLeast p (β+z-(j : ℤ)) (u j))
    (hw : ∀ ℓ, ValAtLeast p 0 (w ℓ)) :
    ValAtLeast p (β+z-(m : ℤ)+1+(a : ℤ)+(b : ℤ))
      (regularIsolatedWeight m a b u w) := by
  unfold regularIsolatedWeight
  apply valAtLeast_sum
  intro ℓ hℓ
  have h := mem_Icc.mp hℓ
  apply valAtLeast_mono (valAtLeast_mul (hw ℓ) (hu (m-ℓ-a-b)))
  have hm : (m-ℓ-a-b : ℕ) + ℓ+a+b = m := by omega
  have hm' : ((m-ℓ-a-b : ℕ) : ℤ)+(ℓ : ℤ)+(a : ℤ)+(b : ℤ) = (m : ℤ) := by
    exact_mod_cast hm
  omega

/-- Uniform slot selection for all the affine coordinates of a regular isolated class. -/
def regularIsolatedSlot (m a : ℕ) (β z : ℤ) : ℤ :=
  if (m : ℤ)-1 ≤ z then β+z-(m : ℤ)+1+2*(a : ℤ) else β

theorem regular_isolated_slot_bound (p : ℕ) [Fact p.Prime] (m a b : ℕ) (β z : ℤ)
    (u w : ℕ → ℚ) (hu₀ : ∀ j : ℕ, ValAtLeast p β (u j))
    (hu₁ : ∀ j : ℕ, ValAtLeast p (β+z-(j : ℤ)) (u j))
    (hw : ∀ ℓ, ValAtLeast p 0 (w ℓ)) :
    DoubledValAtLeast p (regularIsolatedSlot m a β z + regularIsolatedSlot m b β z)
      (regularIsolatedWeight m a b u w) := by
  unfold regularIsolatedSlot
  split_ifs
  · exact doubledValAtLeast_mono (doubledValAtLeast_of_valAtLeast
      (regular_isolated_support_line p m a b β z u w hu₁ hw)) (by omega)
  · exact doubledValAtLeast_mono (doubledValAtLeast_of_valAtLeast
      (regular_isolated_baseline p m a b β u w hu₀ hw)) (by omega)

/-- The fourth Hasse coefficient at the resonant evaluation node, after
factoring out its exact numerator zero and inserting the two monomial jets. -/
def isolatedHasseWeight (zEval a b : ℕ) (A D : ℚ[X]) : ℚ :=
  localQuotient (X^(zEval+a+b)*A) D 4

theorem isolated_hasse_weight_zero (zEval a b : ℕ) (A D : ℚ[X])
    (hD : D.coeff 0 ≠ 0) (h : 5-zEval ≤ a+b) :
    isolatedHasseWeight zEval a b A D = 0 := by
  unfold isolatedHasseWeight
  rw [Padic.localQuotient_X_pow A D hD, ite_eq_right (by omega)]

theorem isolated_hasse_weight_bound (p : ℕ) [Fact p.Prime] (m zEval a b : ℕ)
    (β z : ℤ) (A D : ℚ[X]) (hDne : D.coeff 0 ≠ 0)
    (hA : PolyWeighted p A (β+z-(zEval : ℤ)) 1)
    (hD : PolyWeighted p D (m : ℤ) 1)
    (hDinv : ValAtLeast p (-(m : ℤ)) (D.coeff 0)⁻¹) :
    ValAtLeast p (β+z-(m : ℤ)-4+(a : ℤ)+(b : ℤ))
      (isolatedHasseWeight zEval a b A D) := by
  unfold isolatedHasseWeight
  rw [Padic.localQuotient_X_pow A D hDne]
  split_ifs with h
  · have hsum : ((4-(zEval+a+b) : ℕ) : ℤ)+(zEval : ℤ)+(a : ℤ)+(b : ℤ) = 4 := by
      exact_mod_cast (show 4-(zEval+a+b)+zEval+a+b = 4 by omega)
    apply valAtLeast_mono (localQuotient_weighted p A D _ _ 1 hA hD hDinv _)
    omega
  · exact valAtLeast_zero _ _

def truncatedIsolatedSlot (m zEval a : ℕ) (β z : ℤ) : ℤ :=
  if a < 5-zEval then min β (β+z-(m : ℤ)-4+2*(a : ℤ)) else β

/-- The full isolated entry may add a regular remainder to the Hasse
coefficient. The head slots have the two competing valuation floors.
The tail slots retain the baseline floor. -/
theorem truncated_isolated_slot_bound (p : ℕ) [Fact p.Prime]
    (m zEval a b : ℕ) (β z : ℤ) (A D : ℚ[X]) (R : ℚ) (hDne : D.coeff 0 ≠ 0)
    (hA : PolyWeighted p A (β+z-(zEval : ℤ)) 1)
    (hD : PolyWeighted p D (m : ℤ) 1)
    (hDinv : ValAtLeast p (-(m : ℤ)) (D.coeff 0)⁻¹)
    (hR : ValAtLeast p β R) :
    DoubledValAtLeast p (truncatedIsolatedSlot m zEval a β z +
      truncatedIsolatedSlot m zEval b β z) (isolatedHasseWeight zEval a b A D+R) := by
  let s := truncatedIsolatedSlot m zEval a β z + truncatedIsolatedSlot m zEval b β z
  have hslot (j : ℕ) : truncatedIsolatedSlot m zEval j β z ≤ β := by
    unfold truncatedIsolatedSlot
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hreg : DoubledValAtLeast p s R := doubledValAtLeast_mono
    (doubledValAtLeast_of_valAtLeast hR) (by dsimp [s]; have ha := hslot a; have hb := hslot b; omega)
  apply doubledValAtLeast_add _ hreg
  by_cases h : 5-zEval ≤ a+b
  · rw [isolated_hasse_weight_zero zEval a b A D hDne h]
    exact doubledValAtLeast_zero _ _
  · have ha : a < 5-zEval := by omega
    have hb : b < 5-zEval := by omega
    have hval := isolated_hasse_weight_bound p m zEval a b β z A D hDne hA hD hDinv
    apply doubledValAtLeast_mono (doubledValAtLeast_of_valAtLeast hval)
    dsimp [s, truncatedIsolatedSlot]
    rw [ite_eq_left ha, ite_eq_left hb]
    have ha' := min_le_right β (β+z-(m : ℤ)-4+2*(a : ℤ))
    have hb' := min_le_right β (β+z-(m : ℤ)-4+2*(b : ℤ))
    omega

/-- A coefficient of a rescaled two-pole numerator with a total of M
denominator factors yields the collision diagonal support line. -/
theorem collision_diagonal_slot_bound (p : ℕ) [Fact p.Prime] (M a b : ℕ)
    (β z : ℤ) (V : ℚ) (hV : ValAtLeast p 0 V) :
    DoubledValAtLeast p ((β+z-(M : ℤ)-4+2*(a : ℤ))+
      (β+z-(M : ℤ)-4+2*(b : ℤ)))
      ((p : ℚ)^(β+z-(M : ℤ)-4+(a : ℤ)+(b : ℤ))*V) := by
  have h := valAtLeast_mul (Padic.atLeast_prime_zpow p (β+z-(M : ℤ)-4+(a : ℤ)+(b : ℤ))) hV
  apply doubledValAtLeast_mono (doubledValAtLeast_of_valAtLeast h)
  omega

end OddZetaFour.G46.Arithmetic
