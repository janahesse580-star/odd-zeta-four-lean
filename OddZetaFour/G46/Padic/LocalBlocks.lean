import OddZetaSix.SixGateLocal
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Finite reciprocal and inverse bounds for the G46 collision heads. -/

noncomputable section
set_option autoImplicit false

namespace OddZetaFour.G46.Padic

open Finset Polynomial
open scoped BigOperators Polynomial

inductive CollisionCase where
  | c94 | c84 | c75 | c66
  deriving DecidableEq

def CollisionCase.m : CollisionCase → ℕ
  | .c94 => 9
  | .c84 => 8
  | .c75 => 7
  | .c66 => 6

def CollisionCase.q : CollisionCase → ℕ
  | .c94 | .c84 => 4
  | .c75 => 5
  | .c66 => 6

def CollisionCase.dim (c : CollisionCase) : ℕ := c.q + 5
def CollisionCase.base (c : CollisionCase) : ℤ := 2 - (c.m : ℤ) - (c.q : ℤ)

/-- A valuation lower bound includes the zero entry. -/
def AtLeast (p : ℕ) (e : ℤ) (x : ℚ) : Prop := x = 0 ∨ e ≤ padicValRat p x

theorem atLeast_zero (p : ℕ) (e : ℤ) : AtLeast p e 0 := Or.inl rfl

theorem atLeast_weaken {p : ℕ} {a b : ℤ} {x : ℚ}
    (hab : a ≤ b) (h : AtLeast p b x) : AtLeast p a x :=
  h.imp_right (le_trans hab)

theorem atLeast_of_integral (p : ℕ) [Fact p.Prime] {x : ℚ}
    (h : x ∈ OddZetaSix.sixGateIntegralRing p) : AtLeast p 0 x :=
  Or.inr ((OddZetaSix.sixGateIntegralRing_mem_iff p x).mp h)

theorem atLeast_integral (p : ℕ) [Fact p.Prime] {x : ℚ}
    (h : AtLeast p 0 x) : x ∈ OddZetaSix.sixGateIntegralRing p := by
  rcases h with rfl | h
  · exact (OddZetaSix.sixGateIntegralRing p).zero_mem
  exact (OddZetaSix.sixGateIntegralRing_mem_iff p x).mpr h

theorem atLeast_mul {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}
    (hx : AtLeast p a x) (hy : AtLeast p b y) : AtLeast p (a+b) (x*y) := by
  by_cases hx0 : x = 0
  · simp [AtLeast, hx0]
  by_cases hy0 : y = 0
  · simp [AtLeast, hy0]
  refine Or.inr ?_
  rw [padicValRat.mul hx0 hy0]
  exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0)

theorem atLeast_add {p : ℕ} [Fact p.Prime] {a : ℤ} {x y : ℚ}
    (hx : AtLeast p a x) (hy : AtLeast p a y) : AtLeast p a (x+y) := by
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  by_cases h0 : x+y = 0
  · exact Or.inl h0
  exact Or.inr (le_trans (le_min (hx.resolve_left hx0) (hy.resolve_left hy0))
    (padicValRat.min_le_padicValRat_add h0))

theorem atLeast_sum {ι : Type*} {p : ℕ} [Fact p.Prime] {a : ℤ}
    (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, AtLeast p a (f i)) :
    AtLeast p a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AtLeast]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact atLeast_add (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prime_zpow_val (p : ℕ) [Fact p.Prime] (a : ℤ) :
    padicValRat p ((p : ℚ) ^ a) = a := by
  rw [padicValRat.zpow, padicValRat.self (Fact.out : p.Prime).one_lt, mul_one]

theorem atLeast_prime_zpow (p : ℕ) [Fact p.Prime] (a : ℤ) :
    AtLeast p a ((p : ℚ) ^ a) :=
  Or.inr (le_of_eq (prime_zpow_val p a).symm)

theorem atLeast_one_add_val_zero {p : ℕ} [Fact p.Prime] {t : ℚ}
    (h : AtLeast p 1 t) : 1+t ≠ 0 ∧ padicValRat p (1+t) = 0 := by
  by_cases ht : t = 0
  · simp [ht]
  have hv := h.resolve_left ht
  have hn : 1+t ≠ 0 := by
    intro hn
    have he : t = -1 := by linarith
    simp [he] at hv
  have hlo := padicValRat.min_le_padicValRat_add (p := p) hn
  have hdiff : 1+t + -t = 1 := by ring
  have hdiff_nz : 1+t + -t ≠ 0 := by rw [hdiff]; norm_num
  have hhi := padicValRat.min_le_padicValRat_add (p := p) hdiff_nz
  rw [hdiff, padicValRat.one, padicValRat.neg] at hhi
  simp only [padicValRat.one] at hlo
  exact ⟨hn, by omega⟩

private def cornerMonomial : CollisionCase → ℚ[X]
  | .c66 => X^10
  | _ => 0

def canonicalReciprocal (c : CollisionCase) : ℚ[X] :=
  (X-1)^c.m - X^5*(X-1)^(c.m-5) + cornerMonomial c

def canonicalDenominator : ℚ[X] := (X-1)^5 + X^5

/-- The finite truncation identity for the normalized reciprocal. -/
theorem canonicalReciprocal_congruence (c : CollisionCase) :
    X^c.dim ∣ (X-1)^(c.m+5) - canonicalDenominator * canonicalReciprocal c := by
  cases c
  · refine ⟨X*(X-1)^4, ?_⟩
    norm_num [CollisionCase.dim, CollisionCase.m, CollisionCase.q,
      canonicalDenominator, canonicalReciprocal, cornerMonomial]
    ring
  · refine ⟨X*(X-1)^3, ?_⟩
    norm_num [CollisionCase.dim, CollisionCase.m, CollisionCase.q,
      canonicalDenominator, canonicalReciprocal, cornerMonomial]
    ring
  · refine ⟨(X-1)^2, ?_⟩
    norm_num [CollisionCase.dim, CollisionCase.m, CollisionCase.q,
      canonicalDenominator, canonicalReciprocal, cornerMonomial]
    ring
  · refine ⟨-4+10*X-10*X^2+5*X^3-2*X^4, ?_⟩
    norm_num [CollisionCase.dim, CollisionCase.m, CollisionCase.q,
      canonicalDenominator, canonicalReciprocal, cornerMonomial]
    ring

private theorem canonical94_expanded :
    canonicalReciprocal .c94 =
      C (-5)*X^8 + C 30*X^7 + C (-80)*X^6 + C 125*X^5 + C (-126)*X^4 +
      C 84*X^3 + C (-36)*X^2 + C 9*X + C (-1) := by
  norm_num [canonicalReciprocal, cornerMonomial, CollisionCase.m, map_neg, map_ofNat]
  ring

private theorem canonical84_expanded :
    canonicalReciprocal .c84 =
      C (-5)*X^7 + C 25*X^6 + C (-55)*X^5 + C 70*X^4 + C (-56)*X^3 +
      C 28*X^2 + C (-8)*X + C 1 := by
  norm_num [canonicalReciprocal, cornerMonomial, CollisionCase.m, map_neg, map_ofNat]
  ring

private theorem canonical75_expanded :
    canonicalReciprocal .c75 =
      C (-5)*X^6 + C 20*X^5 + C (-35)*X^4 + C 35*X^3 + C (-21)*X^2 +
      C 7*X + C (-1) := by
  norm_num [canonicalReciprocal, cornerMonomial, CollisionCase.m, map_neg, map_ofNat]
  ring

private theorem canonical66_expanded :
    canonicalReciprocal .c66 =
      X^10 + C (-5)*X^5 + C 15*X^4 + C (-20)*X^3 + C 15*X^2 +
      C (-6)*X + C 1 := by
  norm_num [canonicalReciprocal, cornerMonomial, CollisionCase.m, map_neg, map_ofNat]
  ring

/-- The only reciprocal coefficient of degree at least `m` is the
degree-ten corner in the (6,6) profile. -/
theorem canonicalReciprocal_high (c : CollisionCase) {k : ℕ} (hk : c.m ≤ k)
    (hcorner : ¬(c = .c66 ∧ k = 10)) :
    (canonicalReciprocal c).coeff k = 0 := by
  cases c <;> simp only [CollisionCase.m, true_and] at hk hcorner
  all_goals
    simp only [canonical94_expanded, canonical84_expanded, canonical75_expanded,
      canonical66_expanded, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    split_ifs <;> first | omega | norm_num

theorem canonicalReciprocal_corner : (canonicalReciprocal .c66).coeff 10 = 1 := by
  norm_num [canonical66_expanded, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_one]

theorem canonicalReciprocal_integral (p : ℕ) [Fact p.Prime] (c : CollisionCase) :
    OddZetaSix.PolyInSubring (OddZetaSix.sixGateIntegralRing p) (canonicalReciprocal c) := by
  let S := OddZetaSix.sixGateIntegralRing p
  have hX : OddZetaSix.PolyInSubring S (X : ℚ[X]) := OddZetaSix.polyInSubring_X
  have hX1 : OddZetaSix.PolyInSubring S (X-1 : ℚ[X]) :=
    OddZetaSix.polyInSubring_sub hX (by simpa using OddZetaSix.polyInSubring_C S.one_mem)
  have hbase := OddZetaSix.polyInSubring_sub (OddZetaSix.polyInSubring_pow hX1 c.m)
    (OddZetaSix.polyInSubring_mul (OddZetaSix.polyInSubring_pow hX 5)
      (OddZetaSix.polyInSubring_pow hX1 (c.m-5)))
  unfold canonicalReciprocal
  apply OddZetaSix.polyInSubring_add hbase
  cases c
  · intro k
    simp [cornerMonomial]
  · intro k
    simp [cornerMonomial]
  · intro k
    simp [cornerMonomial]
  · exact OddZetaSix.polyInSubring_pow hX 10

/-- Reciprocals supplied by the expansion bridge have this finite coefficient
shape. Only coefficients below the matrix dimension are required. -/
def ReciprocalExpansion (p : ℕ) (c : CollisionCase) (g v w : ℕ → ℚ) : Prop :=
  ∀ k < c.dim, g k =
    (∑ j ∈ range (k+1), (canonicalReciprocal c).coeff (k-j)*v j) + (p : ℚ)^6*w k

theorem reciprocal_lower (p : ℕ) [Fact p.Prime] (c : CollisionCase) (g v w : ℕ → ℚ)
    (hexpand : ReciprocalExpansion p c g v w)
    (hv : ∀ j : ℕ, AtLeast p (j : ℤ) (v j))
    (hw : ∀ j, w j ∈ OddZetaSix.sixGateIntegralRing p)
    {k : ℕ} (hk : k < c.dim) (hcorner : ¬(c = .c66 ∧ k = 10)) :
    AtLeast p ((k : ℤ)+1-(c.m : ℤ)) (g k) := by
  rw [hexpand k hk]
  apply atLeast_add
  · apply atLeast_sum
    intro j hj
    have hjk := Finset.mem_range.mp hj
    by_cases hhigh : c.m ≤ k-j
    · have hnot : ¬(c = .c66 ∧ k-j = 10) := by
        rintro ⟨rfl, h⟩
        simp [CollisionCase.dim, CollisionCase.q] at hk
        exact hcorner ⟨rfl, by omega⟩
      rw [canonicalReciprocal_high c hhigh hnot, zero_mul]
      exact atLeast_zero _ _
    · have hcoeff := atLeast_of_integral p (canonicalReciprocal_integral p c (k-j))
      have hm : (k : ℤ)+1-(c.m : ℤ) ≤ (j : ℤ) := by omega
      exact atLeast_weaken hm (by simpa using atLeast_mul hcoeff (hv j))
  · have hsmall : (k : ℤ)+1-(c.m : ℤ) ≤ 6 := by
      cases c <;> simp [CollisionCase.dim, CollisionCase.q, CollisionCase.m] at * <;> omega
    apply atLeast_weaken hsmall
    simpa using atLeast_mul (atLeast_prime_zpow p 6) (atLeast_of_integral p (hw k))

theorem reciprocal_corner_unit (p : ℕ) [Fact p.Prime] (g v w : ℕ → ℚ)
    (hexpand : ReciprocalExpansion p .c66 g v w)
    (hv : ∀ j : ℕ, AtLeast p (j : ℤ) (v j))
    (hw : ∀ j, w j ∈ OddZetaSix.sixGateIntegralRing p)
    (hv0 : v 0 = 1) : g 10 ≠ 0 ∧ padicValRat p (g 10) = 0 := by
  rw [hexpand 10 (by decide), Finset.sum_range_succ', Nat.sub_zero,
    canonicalReciprocal_corner, hv0, mul_one]
  have hsum : AtLeast p 1
      (∑ j ∈ range 10, (canonicalReciprocal .c66).coeff (10-(j+1))*v (j+1)) := by
    apply atLeast_sum
    intro j _
    apply atLeast_weaken (b := ((j+1 : ℕ) : ℤ)) (by omega)
    simpa using atLeast_mul
      (atLeast_of_integral p (canonicalReciprocal_integral p .c66 (10-(j+1)))) (hv (j+1))
  have hrest : AtLeast p 1 ((p : ℚ)^6*w 10) :=
    atLeast_weaken (b := 6) (by norm_num)
      (by simpa using atLeast_mul (atLeast_prime_zpow p 6) (atLeast_of_integral p (hw 10)))
  rw [add_right_comm, add_comm _ (1 : ℚ)]
  exact atLeast_one_add_val_zero (atLeast_add hsum hrest)

/-- Candidate inverse of a rescaled antitriangular Toeplitz head. -/
def inverseEntry (p : ℕ) (c : CollisionCase) (g : ℕ → ℚ)
    (i j : Fin c.dim) : ℚ :=
  if c.dim-1 ≤ (i : ℕ)+(j : ℕ) then
    (p : ℚ)^(-c.base - (i : ℤ) - (j : ℤ)) * g ((i : ℕ)+(j : ℕ)-(c.dim-1))
  else 0

theorem inverseEntry_lower (p : ℕ) [Fact p.Prime] (c : CollisionCase) (g v w : ℕ → ℚ)
    (hexpand : ReciprocalExpansion p c g v w)
    (hv : ∀ j : ℕ, AtLeast p (j : ℤ) (v j))
    (hw : ∀ j, w j ∈ OddZetaSix.sixGateIntegralRing p)
    (i j : Fin c.dim)
    (hcorner : ¬(c = .c66 ∧ (i : ℕ) = 10 ∧ (j : ℕ) = 10)) :
    AtLeast p (-5) (inverseEntry p c g i j) := by
  unfold inverseEntry
  split
  next h =>
    let k := (i : ℕ)+(j : ℕ)-(c.dim-1)
    have hi := i.isLt
    have hj := j.isLt
    have hdim : 0 < c.dim := by cases c <;> decide
    have hk : k < c.dim := by dsimp [k]; omega
    have hno : ¬(c = .c66 ∧ k = 10) := by
      rintro ⟨rfl, hk10⟩
      apply hcorner
      simp [CollisionCase.dim, CollisionCase.q, k] at hi hj hk10
      exact ⟨rfl, by omega, by omega⟩
    have hlower := atLeast_mul
      (atLeast_prime_zpow p (-c.base - (i : ℤ) - (j : ℤ)))
      (reciprocal_lower p c g v w hexpand hv hw hk hno)
    have hexp : -c.base - (i : ℤ) - (j : ℤ) + ((k : ℤ)+1-(c.m : ℤ)) = -5 := by
      cases c <;>
        simp [CollisionCase.base, CollisionCase.dim, CollisionCase.m, CollisionCase.q, k] at * <;>
        omega
    rw [hexp] at hlower
    exact hlower
  next _ => exact atLeast_zero _ _

theorem inverseEntry_smul_integral (p : ℕ) [Fact p.Prime] (c : CollisionCase) (g v w : ℕ → ℚ)
    (hexpand : ReciprocalExpansion p c g v w)
    (hv : ∀ j : ℕ, AtLeast p (j : ℤ) (v j))
    (hw : ∀ j, w j ∈ OddZetaSix.sixGateIntegralRing p)
    (i j : Fin c.dim)
    (hcorner : ¬(c = .c66 ∧ (i : ℕ) = 10 ∧ (j : ℕ) = 10)) :
    (p : ℚ)^5 * inverseEntry p c g i j ∈ OddZetaSix.sixGateIntegralRing p := by
  apply atLeast_integral
  simpa using atLeast_mul (atLeast_prime_zpow p 5)
    (inverseEntry_lower p c g v w hexpand hv hw i j hcorner)

def collision66Last : Fin CollisionCase.c66.dim := ⟨10, by decide⟩

theorem inverseEntry_corner (p : ℕ) [Fact p.Prime] (g v w : ℕ → ℚ)
    (hexpand : ReciprocalExpansion p .c66 g v w)
    (hv : ∀ j : ℕ, AtLeast p (j : ℤ) (v j))
    (hw : ∀ j, w j ∈ OddZetaSix.sixGateIntegralRing p)
    (hv0 : v 0 = 1) :
    inverseEntry p .c66 g collision66Last collision66Last ≠ 0 ∧
      padicValRat p (inverseEntry p .c66 g collision66Last collision66Last) = -10 := by
  have hentry : inverseEntry p .c66 g collision66Last collision66Last = (p : ℚ)^(-10 : ℤ)*g 10 := by
    simp [inverseEntry, collision66Last, CollisionCase.dim, CollisionCase.q, CollisionCase.m,
      CollisionCase.base]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨hg0, hg⟩ := reciprocal_corner_unit p g v w hexpand hv hw hv0
  rw [hentry]
  refine ⟨mul_ne_zero (zpow_ne_zero _ hp0) hg0, ?_⟩
  rw [padicValRat.mul (zpow_ne_zero _ hp0) hg0, prime_zpow_val, hg, add_zero]

/-! The one-coordinate Schur cutoff. The lower-right entry `w` belongs to
the inverse of the full head. Instantiating this at `Fin 10 ⊕ Unit` cuts the
eleventh coordinate of the (6,6) head. -/

def scalarBlock (w : ℚ) : Matrix Unit Unit ℚ := fun _ _ => w

private theorem scalarBlock_mul_inv (w : ℚ) (hw : w ≠ 0) :
    scalarBlock w * scalarBlock w⁻¹ = 1 := by
  ext i j
  cases i
  cases j
  simp [Matrix.mul_apply, scalarBlock, hw]

def cutoffInverse {ι : Type*} [Fintype ι] (C : Matrix ι ι ℚ)
    (U : Matrix ι Unit ℚ) (V : Matrix Unit ι ℚ) (w : ℚ) : Matrix ι ι ℚ :=
  C - U * scalarBlock w⁻¹ * V

theorem cutoff_inverse_and_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι ℚ) (a u : Matrix ι Unit ℚ) (b v : Matrix Unit ι ℚ)
    (d : Matrix Unit Unit ℚ) (w : ℚ) (hw : w ≠ 0)
    (h : Matrix.fromBlocks A a b d * Matrix.fromBlocks C u v (scalarBlock w) = 1) :
    A * cutoffInverse C u v w = 1 ∧
      A.det = (Matrix.fromBlocks A a b d).det*w := by
  have hblock :
      Matrix.fromBlocks A a b d * Matrix.fromBlocks C u v (scalarBlock w) =
        Matrix.fromBlocks (1 : Matrix ι ι ℚ) 0 0 (1 : Matrix Unit Unit ℚ) := by
    rw [Matrix.fromBlocks_one, h]
  have h11 : A*C+a*v = 1 := by
    simpa only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
      using congrArg Matrix.toBlocks₁₁ hblock
  have h12 : A*u+a*scalarBlock w = 0 := by
    simpa only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]
      using congrArg Matrix.toBlocks₁₂ hblock
  have hneg : A*u = -(a*scalarBlock w) := eq_neg_iff_add_eq_zero.mpr h12
  have hww := scalarBlock_mul_inv w hw
  have hhead : A * cutoffInverse C u v w = 1 := by
    unfold cutoffInverse
    rw [Matrix.mul_sub, ← Matrix.mul_assoc A (u * scalarBlock w⁻¹) v,
      ← Matrix.mul_assoc A u, hneg, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add,
      Matrix.mul_assoc a (scalarBlock w), hww, Matrix.mul_one, h11]
  have hww' : scalarBlock w⁻¹ * scalarBlock w = 1 := by
    simpa only [inv_inv] using scalarBlock_mul_inv w⁻¹ (inv_ne_zero hw)
  letI : Invertible (scalarBlock w) := ⟨scalarBlock w⁻¹, hww', hww⟩
  have hinv : ⅟(scalarBlock w) = scalarBlock w⁻¹ := invOf_eq_right_inv hww
  have hdet : (Matrix.fromBlocks C u v (scalarBlock w)).det = w*(cutoffInverse C u v w).det := by
    rw [Matrix.det_fromBlocks₂₂, hinv, cutoffInverse, Matrix.det_unique]
    rfl
  have hfull := congrArg Matrix.det h
  rw [Matrix.det_mul, hdet, Matrix.det_one, ← mul_assoc] at hfull
  have hheadD := congrArg Matrix.det hhead
  rw [Matrix.det_mul, Matrix.det_one] at hheadD
  have hn : (cutoffInverse C u v w).det ≠ 0 := by
    intro hn
    rw [hn, mul_zero] at hheadD
    norm_num at hheadD
  exact ⟨hhead, mul_right_cancel₀ hn (hheadD.trans hfull.symm)⟩

theorem cutoffInverse_lower (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℚ) (u : Matrix ι Unit ℚ) (v : Matrix Unit ι ℚ) (w : ℚ)
    (hC : ∀ i j, AtLeast p (-5) (C i j))
    (hu : ∀ i, AtLeast p (-5) (u i ()))
    (hv : ∀ j, AtLeast p (-5) (v () j))
    (hw : padicValRat p w = -10) (i j : ι) :
    AtLeast p (-5) (cutoffInverse C u v w i j) := by
  have hwi : AtLeast p 10 w⁻¹ := Or.inr (by simp [hw])
  have hprod : AtLeast p 0 (u i ()*w⁻¹*v () j) := by
    simpa using atLeast_mul (atLeast_mul (hu i) hwi) (hv j)
  have hneg : AtLeast p (-5) (-(u i ()*w⁻¹*v () j)) := by
    have he := atLeast_weaken (p := p) (a := -5) (b := 0) (by norm_num) hprod
    simpa [AtLeast] using he
  simpa [cutoffInverse, Matrix.mul_apply, scalarBlock, sub_eq_add_neg] using
    atLeast_add (hC i j) hneg

theorem cutoffInverse_smul_integral (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℚ) (u : Matrix ι Unit ℚ) (v : Matrix Unit ι ℚ) (w : ℚ)
    (hC : ∀ i j, AtLeast p (-5) (C i j))
    (hu : ∀ i, AtLeast p (-5) (u i ()))
    (hv : ∀ j, AtLeast p (-5) (v () j))
    (hw : padicValRat p w = -10) (i j : ι) :
    (p : ℚ)^5 * cutoffInverse C u v w i j ∈ OddZetaSix.sixGateIntegralRing p := by
  apply atLeast_integral
  simpa using atLeast_mul (atLeast_prime_zpow p 5)
    (cutoffInverse_lower p C u v w hC hu hv hw i j)

theorem cutoff_shear_lower (p : ℕ) [Fact p.Prime] {u w : ℚ}
    (hu : AtLeast p (-5) u) (hw : padicValRat p w = -10) :
    AtLeast p 5 (u*w⁻¹) := by
  have hwi : AtLeast p 10 w⁻¹ := Or.inr (by simp [hw])
  simpa using atLeast_mul hu hwi

/-! Upper triangular Toeplitz products encode truncated coefficient
convolution. Reversal then turns them into the antitriangular head blocks. -/

def upperToeplitz (d : ℕ) (a : ℕ → ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  fun i j => if (i : ℕ) ≤ (j : ℕ) then a ((j : ℕ)-(i : ℕ)) else 0

def TruncatedInverse (d : ℕ) (a g : ℕ → ℚ) : Prop :=
  ∀ k < d, ∑ j ∈ range (k+1), a j*g (k-j) = if k = 0 then 1 else 0

private theorem upperToeplitz_mul_entry {d : ℕ} (a g : ℕ → ℚ)
    (i j : Fin d) (hij : (i : ℕ) ≤ (j : ℕ)) :
    (upperToeplitz d a * upperToeplitz d g) i j =
      ∑ k ∈ range ((j : ℕ)-(i : ℕ)+1), a k*g ((j : ℕ)-(i : ℕ)-k) := by
  classical
  let s : Finset (Fin d) := Finset.univ.filter
    (fun r => (i : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) ≤ (j : ℕ))
  rw [Matrix.mul_apply]
  calc
    _ = ∑ r ∈ s, upperToeplitz d a i r * upperToeplitz d g r j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro r _ hnr
      by_cases hir : (i : ℕ) ≤ (r : ℕ)
      · have hrj : ¬(r : ℕ) ≤ (j : ℕ) := by
          intro hrj
          apply hnr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir, hrj⟩
        simp [upperToeplitz, hrj]
      · simp [upperToeplitz, hir]
    _ = _ := by
      refine Finset.sum_bij (fun r _ => (r : ℕ)-(i : ℕ)) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_range.mpr (by omega)
      · intro r hr u hu heu
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hr hu
        exact Fin.ext (by omega)
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        have hj := j.isLt
        let r : Fin d := ⟨(i : ℕ)+k, by omega⟩
        refine ⟨r, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          constructor <;> dsimp [r] <;> omega
        · dsimp [r]
          omega
      · intro r hr
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hg : (j : ℕ)-(i : ℕ)-((r : ℕ)-(i : ℕ)) = (j : ℕ)-(r : ℕ) := by omega
        simp [upperToeplitz, hr.1, hr.2, hg]

theorem upperToeplitz_mul_eq_one {d : ℕ} (a g : ℕ → ℚ)
    (hinv : TruncatedInverse d a g) :
    upperToeplitz d a * upperToeplitz d g = 1 := by
  ext i j
  rw [Matrix.one_apply]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · rw [upperToeplitz_mul_entry a g i j hij, hinv _ (by have := j.isLt; omega)]
    have heq : (j : ℕ)-(i : ℕ) = 0 ↔ i = j := by
      constructor
      · intro h
        exact Fin.ext (by omega)
      · rintro rfl
        simp
    simp [heq]
  · have hne : i ≠ j := by rintro rfl; exact hij le_rfl
    simp only [hne, ite_false, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hir : (i : ℕ) ≤ (r : ℕ)
    · have hrj : ¬(r : ℕ) ≤ (j : ℕ) := by omega
      simp [upperToeplitz, hrj]
    · simp [upperToeplitz, hir]

def reverseHead (d : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  fun i j => if i = j.rev then 1 else 0

theorem mul_reverseHead_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) :
    (A*reverseHead d) i j = A i j.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · simp [reverseHead]
  · intro r _ hne
    simp [reverseHead, hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem reverseHead_mul_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) :
    (reverseHead d*A) i j = A i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [reverseHead]
  · intro r _ hne
    have hn : i ≠ r.rev := by
      intro h
      apply hne
      simpa using (congrArg Fin.rev h).symm
    simp [reverseHead, hn]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem reverseHead_square (d : ℕ) : reverseHead d * reverseHead d = 1 := by
  ext i j
  rw [reverseHead_mul_apply, Matrix.one_apply]
  have he : i.rev = j.rev ↔ i = j :=
    ⟨fun h => by simpa using congrArg Fin.rev h, fun h => congrArg Fin.rev h⟩
  simp [reverseHead, he]

def primeDiagonal {d : ℕ} (p : ℕ) (e : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.diagonal fun i => (p : ℚ)^e i

theorem primeDiagonal_cancel {d : ℕ} (p : ℕ) (e : Fin d → ℤ)
    (hp : (p : ℚ) ≠ 0) : primeDiagonal p e * primeDiagonal p (fun i => -e i) = 1 := by
  simp [primeDiagonal, Matrix.diagonal_mul_diagonal, zpow_neg, zpow_ne_zero _ hp]

def localHead (p : ℕ) (c : CollisionCase) (a : ℕ → ℚ) : Matrix (Fin c.dim) (Fin c.dim) ℚ :=
  primeDiagonal p (fun i => c.base+(i : ℤ)) * (upperToeplitz c.dim a * reverseHead c.dim) *
    primeDiagonal p (fun j => (j : ℤ))

def localInverse (p : ℕ) (c : CollisionCase) (g : ℕ → ℚ) : Matrix (Fin c.dim) (Fin c.dim) ℚ :=
  primeDiagonal p (fun i => -(i : ℤ)) * (reverseHead c.dim * upperToeplitz c.dim g) *
    primeDiagonal p (fun j => -(c.base+(j : ℤ)))

theorem localHead_mul_inverse (p : ℕ) (c : CollisionCase) (a g : ℕ → ℚ)
    (hp : (p : ℚ) ≠ 0) (hinv : TruncatedInverse c.dim a g) :
    localHead p c a * localInverse p c g = 1 := by
  let L := primeDiagonal p (fun i : Fin c.dim => c.base+(i : ℤ))
  let R := primeDiagonal p (fun j : Fin c.dim => (j : ℤ))
  let Li := primeDiagonal p (fun i : Fin c.dim => -(c.base+(i : ℤ)))
  let Ri := primeDiagonal p (fun j : Fin c.dim => -(j : ℤ))
  let A := upperToeplitz c.dim a * reverseHead c.dim
  let B := reverseHead c.dim * upperToeplitz c.dim g
  have hR : R*Ri = 1 := primeDiagonal_cancel p _ hp
  have hL : L*Li = 1 := primeDiagonal_cancel p _ hp
  have hAB : A*B = 1 := by
    calc
      A*B = upperToeplitz c.dim a * (reverseHead c.dim * reverseHead c.dim) *
          upperToeplitz c.dim g := by simp [A, B, Matrix.mul_assoc]
      _ = 1 := by rw [reverseHead_square, Matrix.mul_one, upperToeplitz_mul_eq_one a g hinv]
  change L*A*R*(Ri*B*Li) = 1
  calc
    _ = L*(A*((R*Ri)*(B*Li))) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hR, Matrix.one_mul, ← Matrix.mul_assoc A B, hAB, Matrix.one_mul, hL]

theorem localHead_apply (p : ℕ) (c : CollisionCase) (a : ℕ → ℚ) (i j : Fin c.dim)
    (hp : (p : ℚ) ≠ 0) :
    localHead p c a i j =
      if (i : ℕ)+(j : ℕ) < c.dim then
        (p : ℚ)^(c.base+(i : ℤ)+(j : ℤ))*a (c.dim-1-(i : ℕ)-(j : ℕ))
      else 0 := by
  simp only [localHead, primeDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_reverseHead_apply, upperToeplitz, Fin.val_rev]
  have hd := j.isLt
  by_cases h : (i : ℕ)+(j : ℕ) < c.dim
  · have h' : (i : ℕ) ≤ c.dim-((j : ℕ)+1) := by omega
    have hk : c.dim-((j : ℕ)+1)-(i : ℕ) = c.dim-1-(i : ℕ)-(j : ℕ) := by omega
    rw [ite_eq_left h, ite_eq_left h', hk]
    simp only [zpow_add₀ hp]
    ring
  · have h' : ¬(i : ℕ) ≤ c.dim-((j : ℕ)+1) := by omega
    simp [h, h']

theorem localInverse_apply (p : ℕ) (c : CollisionCase) (g : ℕ → ℚ) (i j : Fin c.dim)
    (hp : (p : ℚ) ≠ 0) :
    localInverse p c g i j = inverseEntry p c g i j := by
  simp only [localInverse, primeDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
    reverseHead_mul_apply, upperToeplitz, Fin.val_rev, inverseEntry]
  have hd := i.isLt
  by_cases h : c.dim-1 ≤ (i : ℕ)+(j : ℕ)
  · have h' : c.dim-((i : ℕ)+1) ≤ (j : ℕ) := by omega
    have hk : (j : ℕ)-(c.dim-((i : ℕ)+1)) = (i : ℕ)+(j : ℕ)-(c.dim-1) := by omega
    have he : -c.base-(i : ℤ)-(j : ℤ) = -(i : ℤ)+(-(c.base+(j : ℤ))) := by ring
    rw [ite_eq_left h, ite_eq_left h', hk, he, zpow_add₀ hp]
    ring
  · have h' : ¬c.dim-((i : ℕ)+1) ≤ (j : ℕ) := by omega
    simp [h, h']

theorem upperToeplitz_det (d : ℕ) (a : ℕ → ℚ) :
    (upperToeplitz d a).det = (a 0)^d := by
  have h : (upperToeplitz d a).IsUpperTriangular := by
    intro i j hji
    have hh : ¬(i : ℕ) ≤ (j : ℕ) := not_le_of_gt hji
    simp [upperToeplitz, hh]
  rw [Matrix.det_of_isUpperTriangular h]
  simp [upperToeplitz]

private theorem val_prod_nonzero {ι : Type*} (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏i ∈ s, f i) = ∑i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hf : ∀ i ∈ s, f i ≠ 0 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      padicValRat.mul (h j (Finset.mem_insert_self j s)) (Finset.prod_ne_zero_iff.mpr hf), ih hf]

theorem primeDiagonal_det_val {d : ℕ} (p : ℕ) [Fact p.Prime] (e : Fin d → ℤ) :
    (primeDiagonal p e).det ≠ 0 ∧
      padicValRat p (primeDiagonal p e).det = ∑ i, e i := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold primeDiagonal
  rw [Matrix.det_diagonal]
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ hp), ?_⟩
  rw [val_prod_nonzero p _ _ (fun i _ => zpow_ne_zero _ hp)]
  simp

theorem reverseHead_det_unit (d p : ℕ) [Fact p.Prime] :
    (reverseHead d).det ≠ 0 ∧ padicValRat p (reverseHead d).det = 0 := by
  have hh := congrArg Matrix.det (reverseHead_square d)
  rw [Matrix.det_mul, Matrix.det_one] at hh
  have hn : (reverseHead d).det ≠ 0 := by
    intro hn
    rw [hn, zero_mul] at hh
    exact zero_ne_one hh
  have h := congrArg (padicValRat p) hh
  rw [padicValRat.mul hn hn, padicValRat.one] at h
  exact ⟨hn, by omega⟩

theorem localHead_det_valuation (p : ℕ) [Fact p.Prime] (c : CollisionCase)
    (a : ℕ → ℚ) (ha : a 0 ≠ 0) (hav : padicValRat p (a 0) = 0) :
    (localHead p c a).det ≠ 0 ∧
      padicValRat p (localHead p c a).det = (c.dim : ℤ)*(c.base+(c.dim : ℤ)-1) := by
  obtain ⟨hL, vL⟩ := primeDiagonal_det_val p (fun i : Fin c.dim => c.base+(i : ℤ))
  obtain ⟨hR, vR⟩ := primeDiagonal_det_val p (fun i : Fin c.dim => (i : ℤ))
  obtain ⟨hJ, vJ⟩ := reverseHead_det_unit c.dim p
  have hT : (upperToeplitz c.dim a).det ≠ 0 := by rw [upperToeplitz_det]; exact pow_ne_zero _ ha
  have vT : padicValRat p (upperToeplitz c.dim a).det = 0 := by
    rw [upperToeplitz_det, padicValRat.pow, hav, mul_zero]
  have hz : (∑ i : Fin c.dim, (c.base+(i : ℤ))) + (∑ i : Fin c.dim, (i : ℤ)) =
      (c.dim : ℤ)*(c.base+(c.dim : ℤ)-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => c.base + (i : ℤ)) c.dim,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℤ)) c.dim]
    have hsum : (∑ i ∈ range c.dim, (i : ℤ)) =
        ((c.dim*(c.dim-1)/2 : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum] using
        congrArg (fun n : ℕ => (n : ℤ)) (Finset.sum_range_id c.dim)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum]
    cases c <;> norm_num [CollisionCase.dim, CollisionCase.base, CollisionCase.m, CollisionCase.q]
  unfold localHead
  simp only [Matrix.det_mul]
  refine ⟨mul_ne_zero (mul_ne_zero hL (mul_ne_zero hT hJ)) hR, ?_⟩
  rw [padicValRat.mul (mul_ne_zero hL (mul_ne_zero hT hJ)) hR,
    padicValRat.mul hL (mul_ne_zero hT hJ), padicValRat.mul hT hJ, vL, vR, vT, vJ]
  simpa using hz

theorem localInverse_lower (p : ℕ) [Fact p.Prime] (c : CollisionCase) (g v w : ℕ → ℚ)
    (hexpand : ReciprocalExpansion p c g v w)
    (hv : ∀ j : ℕ, AtLeast p (j : ℤ) (v j))
    (hw : ∀ j, w j ∈ OddZetaSix.sixGateIntegralRing p)
    (i j : Fin c.dim)
    (hcorner : ¬(c = .c66 ∧ (i : ℕ) = 10 ∧ (j : ℕ) = 10)) :
    AtLeast p (-5) (localInverse p c g i j) := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [localInverse_apply p c g i j hp]
  exact inverseEntry_lower p c g v w hexpand hv hw i j hcorner

theorem localInverse_smul_integral (p : ℕ) [Fact p.Prime] (c : CollisionCase)
    (g v w : ℕ → ℚ)
    (hexpand : ReciprocalExpansion p c g v w)
    (hv : ∀ j : ℕ, AtLeast p (j : ℤ) (v j))
    (hw : ∀ j, w j ∈ OddZetaSix.sixGateIntegralRing p)
    (i j : Fin c.dim)
    (hcorner : ¬(c = .c66 ∧ (i : ℕ) = 10 ∧ (j : ℕ) = 10)) :
    (p : ℚ)^5 * localInverse p c g i j ∈ OddZetaSix.sixGateIntegralRing p := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [localInverse_apply p c g i j hp]
  exact inverseEntry_smul_integral p c g v w hexpand hv hw i j hcorner

theorem localInverse_corner (p : ℕ) [Fact p.Prime] (g v w : ℕ → ℚ)
    (hexpand : ReciprocalExpansion p .c66 g v w)
    (hv : ∀ j : ℕ, AtLeast p (j : ℤ) (v j))
    (hw : ∀ j, w j ∈ OddZetaSix.sixGateIntegralRing p)
    (hv0 : v 0 = 1) :
    localInverse p .c66 g collision66Last collision66Last ≠ 0 ∧
      padicValRat p (localInverse p .c66 g collision66Last collision66Last) = -10 := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [localInverse_apply _ _ _ _ _ hp]
  exact inverseEntry_corner p g v w hexpand hv hw hv0

theorem collisionHead_exponent (c : CollisionCase) :
    (c.dim : ℤ)*(c.base+(c.dim : ℤ)-1) =
      match c with
      | .c94 => -27
      | .c84 => -18
      | .c75 => -10
      | .c66 => 0 := by
  cases c <;> decide

end OddZetaFour.G46.Padic
