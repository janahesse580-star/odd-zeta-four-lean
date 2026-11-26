import OddZetaFour.G46.Padic.Basis
import OddZetaSix.B40a.Arithmetic.Valuation
import Mathlib.Data.Nat.Factorization.Basic

/-! The arithmetic logarithm uses the denominator of the actual primitive
normalization. The basis change is separated before applying local estimates. -/

noncomputable section

open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

theorem primitive_content_eq_one (n : ℕ) (h : (Hpoly n).det ≠ 0) :
    integerPolynomialContent (primitive n) = 1 := by
  unfold primitive
  rw [dite_eq_right h]
  exact (Classical.choose_spec
    (Classical.choose_spec (B40a.exists_content_normalization (Hpoly n).det h)).2).2.1

/-- The valuation of the rational content is the exact coefficient floor,
with zero coefficients interpreted as having no constraint. -/
theorem content_padicValRat_ge_iff (n p : ℕ) [Fact p.Prime] (b : ℤ)
    (hdet : (Hpoly n).det ≠ 0) :
    b ≤ padicValRat p (content n) ↔
      ∀ m : Fin 4 →₀ ℕ, ValAtLeast p b ((Hpoly n).det.coeff m) := by
  have hcoeff (m : Fin 4 →₀ ℕ) :
      (Hpoly n).det.coeff m = content n * ((primitive n).coeff m : ℚ) := by
    rw [primitive_det_eq n, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    rfl
  constructor
  · intro hb m
    rw [hcoeff]
    have hv : ValAtLeast p (padicValRat p (content n)) (content n) := Or.inr le_rfl
    have hprod := valAtLeast_mul hv (valAtLeast_intCast p ((primitive n).coeff m))
    rw [add_zero] at hprod
    exact valAtLeast_mono hprod hb
  · intro hb
    obtain ⟨m, hm, hnd⟩ := exists_primitive_coeff_not_dvd (primitive n)
      (primitive_content_eq_one n hdet) p (Fact.out : p.Prime)
    have hne : ((primitive n).coeff m : ℚ) ≠ 0 := by
      exact_mod_cast (MvPolynomial.mem_support_iff.mp hm)
    have hv : padicValRat p ((primitive n).coeff m : ℚ) = 0 := by
      rw [padicValRat.of_int]
      exact_mod_cast padicValInt.eq_zero_of_not_dvd hnd
    have hm' := hb m
    rw [hcoeff m] at hm'
    have hh := valAtLeast_of_ne_zero hm' (mul_ne_zero (content_ne_zero n) hne)
    rwa [padicValRat.mul (content_ne_zero n) hne, hv, add_zero] at hh

theorem content_padicValRat_ge_of_coeff (n p : ℕ) [Fact p.Prime] (b : ℤ) (hb : b ≤ 0)
    (h : ∀ m : Fin 4 →₀ ℕ, ValAtLeast p b ((Hpoly n).det.coeff m)) :
    b ≤ padicValRat p (content n) := by
  by_cases hz : (Hpoly n).det = 0
  · simpa [content, hz] using hb
  · exact (content_padicValRat_ge_iff n p b hz).mpr h

/-- Exact scalar relating the even-factorial basis to the even monomial basis. -/
def basisFactor (n : ℕ) : ℚ :=
  (∏ i : Fin (fourRank n), B40a.squareScaling i)^2

theorem basisFactor_ne_zero (n : ℕ) : basisFactor n ≠ 0 :=
  pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => B40a.squareScaling_ne_zero i)

theorem Hpoly_det_eq_basisFactor_mul (n : ℕ) :
    (Hpoly n).det = MvPolynomial.C (basisFactor n) * (Hpow n).det := by
  rw [Padic.Hpoly_congruence, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Padic.changeMatrix_det, basisFactor, map_pow]
  ring

theorem Hpoly_coeff_bound_of_Hpow (n p : ℕ) [Fact p.Prime] (b : ℤ)
    (h : ∀ m : Fin 4 →₀ ℕ, ValAtLeast p b ((Hpow n).det.coeff m)) :
    ∀ m : Fin 4 →₀ ℕ, ValAtLeast p (padicValRat p (basisFactor n) + b)
      ((Hpoly n).det.coeff m) := by
  intro m
  rw [Hpoly_det_eq_basisFactor_mul, MvPolynomial.coeff_C_mul]
  exact valAtLeast_mul (Or.inr le_rfl) (h m)

/-- The denominator exponent is the positive part of the negated valuation. -/
theorem max_neg_padicValRat_eq_den (p : ℕ) (hp : p.Prime) (q : ℚ) :
    max (0 : ℤ) (-padicValRat p q) = (padicValNat p q.den : ℤ) := by
  rw [padicValRat_def]
  rcases Rat.num_or_den_zero_padicVal q hp with h | h
  · rw [h]
    simp
  · rw [h, Nat.cast_zero, sub_zero, max_eq_left]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)

def primeExponent (n p : ℕ) : ℝ :=
  (max (0 : ℤ) (-padicValRat p (content n)) : ℤ)

theorem primeExponent_nonneg (n p : ℕ) : 0 ≤ primeExponent n p := by
  unfold primeExponent
  exact_mod_cast le_max_left (0 : ℤ) (-padicValRat p (content n))

theorem log_nat_eq_prime_cost (a : ℕ) (ha : a ≠ 0) :
    Real.log (a : ℝ) =
      ∑ p ∈ a.primeFactors, (padicValNat p a : ℝ) * Real.log (p : ℝ) := by
  have hfac : (∏ p ∈ a.primeFactors, p ^ a.factorization p) = a :=
    Nat.prod_factorization_pow_eq_self ha
  conv_lhs => rw [← hfac]
  push_cast
  rw [Real.log_prod (fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (by exact_mod_cast hpr.ne_zero))]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Real.log_pow, Nat.factorization_def a (Nat.prime_of_mem_primeFactors hp)]

/-- The exact logarithm of the reduced denominator, summed over its support. -/
theorem log_den_eq_prime_cost (q : ℚ) :
    Real.log (q.den : ℝ) =
      ∑ p ∈ q.den.primeFactors, (padicValNat p q.den : ℝ) * Real.log (p : ℝ) :=
  log_nat_eq_prime_cost q.den q.den_nz

theorem abs_inv_le_den (q : ℚ) (hq : q ≠ 0) : |(q : ℝ)|⁻¹ ≤ (q.den : ℝ) := by
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hqR : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den q).symm
  rw [hqR, abs_div, inv_div, abs_of_pos hden]
  have hnum : (1 : ℤ) ≤ |q.num| := by
    have := abs_pos.mpr (Rat.num_ne_zero.mpr hq)
    omega
  exact div_le_self hden.le (by exact_mod_cast hnum)

/-- Any finite set containing the denominator primes bounds the reciprocal
content by its weighted prime sum. -/
theorem inv_content_le_exp_of_prime_cover (n : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime)
    (hcover : (content n).den.primeFactors ⊆ S) :
    |(content n : ℝ)|⁻¹ ≤ Real.exp (∑ p ∈ S, primeExponent n p * Real.log (p : ℝ)) := by
  have hden : (0 : ℝ) < ((content n).den : ℝ) := by exact_mod_cast (content n).den_pos
  refine (abs_inv_le_den _ (content_ne_zero n)).trans ?_
  rw [← Real.exp_log hden]
  apply Real.exp_le_exp.mpr
  rw [log_den_eq_prime_cost]
  refine (le_of_eq (Finset.sum_congr rfl ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hcover ?_)
  · intro p hp
    rw [primeExponent, max_neg_padicValRat_eq_den p (Nat.prime_of_mem_primeFactors hp)]
    simp
  · intro p hp _
    exact mul_nonneg (primeExponent_nonneg n p)
      (Real.log_nonneg (by exact_mod_cast (hS p hp).one_lt.le))

end OddZetaFour.G46.Arithmetic

