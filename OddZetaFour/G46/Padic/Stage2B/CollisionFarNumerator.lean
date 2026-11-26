import OddZetaFour.G46.Padic.RegularPrincipal

/-! The far numerator of a collision is an actual unit at the near pole. -/

noncomputable section
set_option autoImplicit false

namespace OddZetaFour.G46.Padic

open Finset OddZetaSix Polynomial
open scoped Polynomial

private theorem not_dvd_between_multiples {p z j : ℤ} (hp : 0 < p)
    (hlo : j*p < z) (hhi : z < (j+1)*p) : ¬ p ∣ z := by
  rintro ⟨a,ha⟩
  rw [ha, mul_comm p a] at hlo hhi
  have h1 : j < a := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h hp.le)) hlo
  have h2 : a < j+1 := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h hp.le)) hhi
  omega

private def LocalUnitValue (p : ℕ) (a : ℚ) : Prop :=
  a ≠ 0 ∧ padicValRat p a = 0

private theorem localUnitValue_of_not_dvd (p : ℕ) [Fact p.Prime] (z : ℤ)
    (h : ¬ (p : ℤ) ∣ z) : LocalUnitValue p (z : ℚ) := by
  have hz : z ≠ 0 := fun e => h (e.symm ▸ dvd_zero _)
  refine ⟨by exact_mod_cast hz, ?_⟩
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h]
  rfl

private theorem LocalUnitValue.mul {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : LocalUnitValue p a) (hb : LocalUnitValue p b) : LocalUnitValue p (a*b) :=
  ⟨mul_ne_zero ha.1 hb.1, by rw [padicValRat.mul ha.1 hb.1, ha.2, hb.2, add_zero]⟩

private theorem localUnitValue_prod {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (h : ∀ i ∈ s, LocalUnitValue p (f i)) :
    LocalUnitValue p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LocalUnitValue]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem zeroFactorBounds (b : Fin 5) :
    -4 ≤ zeroStart b ∧
      zeroStart b + (zeroLength b : ℤ) ≤ 12 ∧
      (zeroEnd b : ℤ) ≤ 12 ∧
      (zeroLength b : ℤ) - (zeroEnd b : ℤ) ≤ 4 := by
  fin_cases b <;> decide

/-- The first nontrivial Taylor coefficient of the far numerator is a unit.
At the chosen pole all left zero factors lie strictly between `-2p` and
`-p` and all right zero factors lie strictly between 0 and `p`. -/
theorem collisionFarNumerator_eval_unit {n r : ℕ} [hp : Fact (windowPrime n).Prime]
    (hr : r ≤ 39*n/2) (halias : 16*n < r) :
    let k := center n+(windowPrime n-r)
    (numerator n).eval (-(k : ℚ)) ≠ 0 ∧
      padicValRat (windowPrime n) ((numerator n).eval (-(k : ℚ))) = 0 := by
  let p := windowPrime n
  let k := center n+(p-r)
  have hrp : r ≤ p := by dsimp [p,windowPrime]; omega
  have hpZ : (p : ℤ) = 39*(n : ℤ)+1 := by simp [p,windowPrime]
  have hcZ : (center n : ℤ) = 41*(n : ℤ)+1 := by simp [center]
  have hkZ : (k : ℤ) = 80*(n : ℤ)+2-r := by
    dsimp only [k]
    rw [Nat.cast_add, Nat.cast_sub hrp, hcZ, hpZ]
    ring
  have hrr : 2*(r : ℤ) ≤ 39*(n : ℤ) := by
    exact_mod_cast (show 2*r ≤ 39*n by omega)
  have hrr' : 16*(n : ℤ) < (r : ℤ) := by exact_mod_cast halias
  have hnZ : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hp_pos : (0 : ℤ) < p := by omega
  change LocalUnitValue p ((numerator n).eval (-(k : ℚ)))
  rw [numerator, eval_mul, eval_prod, eval_add, eval_X, eval_C]
  apply LocalUnitValue.mul
  · let z : ℤ := (center n : ℤ)-k
    have heq : -(k : ℚ)+(center n : ℚ) = (z : ℚ) := by
      dsimp [z]
      push_cast
      ring
    rw [heq]
    apply localUnitValue_of_not_dvd
    exact not_dvd_between_multiples (j := -1) hp_pos (by dsimp [z]; omega)
      (by dsimp [z]; omega)
  · apply localUnitValue_prod
    intro b _
    obtain ⟨hb0,hbL,hbR,hbU⟩ := zeroFactorBounds b
    rw [eval_mul]
    apply LocalUnitValue.mul
    · rw [leftZeroBlock, rising, eval_prod]
      apply localUnitValue_prod
      intro i hi
      have hi' : (i : ℤ) < (zeroLength b : ℤ) * n := by
        exact_mod_cast (mem_range.mp hi)
      let z : ℤ := zeroStart b * n + 1 + i - k
      have heq :
          (X + C ((zeroStart b : ℚ) * n + 1 + i)).eval (-(k : ℚ)) = (z : ℚ) := by
        simp only [eval_add, eval_X, eval_C, z]
        push_cast
        ring
      rw [heq]
      have hlow := mul_le_mul_of_nonneg_right hb0 hnZ
      have hhigh := mul_le_mul_of_nonneg_right hbL hnZ
      rw [add_mul] at hhigh
      have hiZ : (0 : ℤ) ≤ i := Int.natCast_nonneg i
      apply localUnitValue_of_not_dvd
      exact not_dvd_between_multiples (j := -2) hp_pos
        (by dsimp only [z]; omega) (by dsimp only [z]; omega)
    · rw [rightZeroBlock, rising, eval_prod]
      apply localUnitValue_prod
      intro i hi
      have hi' : (i : ℤ) < (zeroLength b : ℤ) * n := by
        exact_mod_cast (mem_range.mp hi)
      let z : ℤ := 2*(center n : ℤ) - (zeroEnd b : ℤ)*n + i - k
      have heq :
          (X + C (2*(center n : ℚ) - (zeroEnd b : ℚ)*n + i)).eval (-(k : ℚ)) = (z : ℚ) := by
        simp only [eval_add, eval_X, eval_C, z]
        push_cast
        ring
      rw [heq]
      have hlow := mul_le_mul_of_nonneg_right hbR hnZ
      have hhigh := mul_le_mul_of_nonneg_right hbU hnZ
      rw [sub_mul] at hhigh
      have hiZ : (0 : ℤ) ≤ i := Int.natCast_nonneg i
      apply localUnitValue_of_not_dvd
      exact not_dvd_between_multiples (j := 0) hp_pos
        (by dsimp only [z]; omega) (by dsimp only [z]; omega)

/-- Divide a jet polynomial by its constant factor before dilating it. -/
def normalizeJetFactor (P : ℚ[X]) : ℚ[X] :=
  C ((P.coeff 0)⁻¹) * P

theorem normalizeJetFactor_zero {P : ℚ[X]} (hP : P.coeff 0 ≠ 0) :
    (normalizeJetFactor P).coeff 0 = 1 := by
  rw [normalizeJetFactor, coeff_C_mul, inv_mul_cancel₀ hP]

theorem normalizeJetFactor_integral (p : ℕ) [Fact p.Prime] {P : ℚ[X]}
    (hP : PolyInSubring (sixGateIntegralRing p) P)
    (h0 : P.coeff 0 ≠ 0) (hval : padicValRat p (P.coeff 0) = 0) :
    PolyInSubring (sixGateIntegralRing p) (normalizeJetFactor P) :=
  polyInSubring_mul (polyInSubring_C (sixGateIntegralRing_inv_of_unit p _ h0 hval)) hP

/-- The numerator appearing in the shifted, normalized far-factor jet. -/
def collisionFarNumerator (n r : ℕ) : ℚ[X] :=
  let k := center n + (windowPrime n-r)
  normalizeJetFactor (taylor (-(k : ℚ)) (numerator n))

theorem collisionFarNumerator_properties {n r : ℕ} [Fact (windowPrime n).Prime]
    (hr : r ≤ 39*n/2) (halias : 16*n < r) :
    PolyInSubring (sixGateIntegralRing (windowPrime n)) (collisionFarNumerator n r) ∧
      (collisionFarNumerator n r).coeff 0 = 1 := by
  let k := center n + (windowPrime n-r)
  have hu := collisionFarNumerator_eval_unit hr halias
  change (numerator n).eval (-(k : ℚ)) ≠ 0 ∧
    padicValRat (windowPrime n) ((numerator n).eval (-(k : ℚ))) = 0 at hu
  let P := taylor (-(k : ℚ)) (numerator n)
  have hcoeff : P.coeff 0 = (numerator n).eval (-(k : ℚ)) := taylor_coeff_zero _ _
  have hP : P.coeff 0 ≠ 0 := by rw [hcoeff]; exact hu.1
  change PolyInSubring _ (normalizeJetFactor P) ∧ (normalizeJetFactor P).coeff 0 = 1
  refine ⟨normalizeJetFactor_integral _ (polyInSubring_taylor (numerator_integral n _)
    ((sixGateIntegralRing (windowPrime n)).neg_mem (natCast_mem _ _))) hP ?_,
    normalizeJetFactor_zero hP⟩
  rw [hcoeff]
  exact hu.2

end OddZetaFour.G46.Padic
