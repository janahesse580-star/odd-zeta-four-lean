import OddZetaFour.G46.Arithmetic.SignedCauchyBinet
import OddZetaSix.B40a.Identity.Basis

/-! Pull back even-basis Taylor bounds to the square variable at a unit node. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem coeff_comp_X_mul (F G : ℚ[X]) (a : ℕ) :
    (F.comp (X * G)).coeff a =
      ∑ b ∈ range (a + 1), F.coeff b * (((X : ℚ[X]) * G) ^ b).coeff a := by
  let N := max F.natDegree a + 1
  have hdeg : F.natDegree < N := by dsimp only [N]; omega
  have ha : a + 1 ≤ N := by dsimp only [N]; omega
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow' hdeg]
  simp only [Polynomial.sum_comp, finsetSum_coeff, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
  symm
  apply Finset.sum_subset (range_mono ha)
  intro b _ hb
  have hab : a < b := by simpa [mem_range] using hb
  rw [mul_pow, coeff_X_pow_mul', ite_eq_right (not_le_of_gt hab), mul_zero]

private theorem coeff_comp_X_mul_diag (G : ℚ[X]) (a : ℕ) :
    (((X : ℚ[X]) * G) ^ a).coeff a = G.coeff 0 ^ a := by
  rw [mul_pow, coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self, coeff_zero_eq_eval_zero,
    eval_pow, coeff_zero_eq_eval_zero]

private theorem squarePullback_coeff_integral (p : ℕ) [Fact p.Prime] (u : ℤ) (a b : ℕ) :
    ValAtLeast p 0 ((((X : ℚ[X]) * (X+C (u : ℚ))) ^ b).coeff a) := by
  let Q : ℤ[X] := X * (X + C u)
  have he : (Q ^ b).map (Int.castRingHom ℚ) = (X * (X + C (u : ℚ))) ^ b := by simp [Q]
  rw [← he, coeff_map]
  exact valAtLeast_intCast p _

private theorem padicValRat_intUnit (p : ℕ) [Fact p.Prime] (u : ℤ)
    (h : ¬(p : ℤ) ∣ u) : padicValRat p (u : ℚ) = 0 := by
  rw [padicValRat.of_int, padicValInt, padicValNat.eq_zero_of_not_dvd]
  · rfl
  · exact fun hd => h (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))

/-- The substitution Y = X⋅(X+u) has a valuation-preserving triangular
inverse when the integer u is a p-adic unit. -/
theorem valAtLeast_of_unitQuadraticPullback (p k : ℕ) [Fact p.Prime]
    (F : ℚ[X]) (u : ℤ) (hu : ¬(p : ℤ) ∣ u)
    (hF : ∀ a : ℕ, ValAtLeast p (-min (a : ℤ) (k : ℤ))
      ((F.comp (X * (X + C (u : ℚ)))).coeff a)) (a : ℕ) :
    ValAtLeast p (-min (a : ℤ) (k : ℤ)) (F.coeff a) := by
  have hu₀ : u ≠ 0 := fun h => hu (by simp [h])
  have hu₀' : (u : ℚ) ≠ 0 := by exact_mod_cast hu₀
  have hva : padicValRat p (u : ℚ) = 0 := padicValRat_intUnit p u hu
  induction a using Nat.strong_induction_on with
  | h a ih =>
    let G : ℚ[X] := X + C (u : ℚ)
    let T := ∑ b ∈ range a, F.coeff b * ( (X * G) ^ b).coeff a
    have hsum : ValAtLeast p (-min (a : ℤ) (k : ℤ)) T := by
      apply valAtLeast_sum
      intro b hb
      have hab : b < a := mem_range.mp hb
      have he := valAtLeast_mul (ih b hab) (squarePullback_coeff_integral p u a b)
      refine valAtLeast_mono he ?_
      rw [add_zero, neg_le_neg_iff]
      exact min_le_min_right _ (by exact_mod_cast Nat.le_of_lt hab)
    have he : (F.comp (X*G)).coeff a = T + F.coeff a * (u : ℚ)^a := by
      rw [coeff_comp_X_mul, Finset.sum_range_succ, coeff_comp_X_mul_diag]
      simp [T, G]
    have hv := hF a
    change ValAtLeast p _ ((F.comp (X*G)).coeff a) at hv
    rw [he] at hv
    have hprod := valAtLeast_sub hv hsum
    rw [add_sub_cancel_left] at hprod
    by_cases hz : F.coeff a = 0
    · exact Or.inl hz
    · right
      have hv' := valAtLeast_of_ne_zero hprod (mul_ne_zero hz (pow_ne_zero _ hu₀'))
      rw [padicValRat.mul hz (pow_ne_zero _ hu₀'), padicValRat.pow, hva, mul_zero, add_zero] at hv'
      exact hv'

private theorem unitQuadraticPullback_evenSquare (i : ℕ) (x : ℤ) :
    (taylor ((x^2 : ℤ) : ℚ) (B40a.inSquareBasis i)).comp
      (X * (X+C ((2*x : ℤ) : ℚ))) = taylor (x : ℚ) (evenBasis i) := by
  rw [taylor_apply, taylor_apply, ← B40a.inSquareBasis_comp, comp_assoc, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp, pow_comp, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, map_mul, map_pow, map_ofNat]
  ring

theorem valAtLeast_squareBasis_taylor_unit (p i : ℕ) [Fact p.Prime] (hi : 2*i < p^2)
    (x : ℤ) (hx : ¬(p : ℤ) ∣ 2*x) (a : ℕ) :
    ValAtLeast p (-min (a : ℤ) ((2*i/p : ℕ) : ℤ))
      ((taylor ((x^2 : ℤ) : ℚ) (B40a.inSquareBasis i)).coeff a) := by
  apply valAtLeast_of_unitQuadraticPullback p (2*i/p) _ (2*x) hx _ a
  intro j
  rw [unitQuadraticPullback_evenSquare]
  exact ratValAtLeast_intCast_iff.mp (by
    simpa only [Int.cast_neg, Int.cast_min, Int.cast_natCast, taylorCoeff, Int.cast_zero, taylor_zero] using
      ratValAtLeast_evenBasis_taylor p i hi x j)

/-- At the center, allowing the full row factorial loss avoids a unit
assumption on the square-coordinate derivative. -/
theorem valAtLeast_squareBasis_center (p i : ℕ) [Fact p.Prime] (hi : 2*i < p^2) (a : ℕ) :
    ValAtLeast p (-((2*i/p : ℕ) : ℤ)) ((B40a.inSquareBasis i).coeff a) := by
  have he : (evenBasis i).coeff (2*a) = (B40a.inSquareBasis i).coeff a := by
    rw [← B40a.inSquareBasis_comp, ← expand_eq_comp_X_pow, coeff_expand_mul' (by decide : 0 < 2)]
  rw [← he]
  have h := ratValAtLeast_intCast_iff.mp (by
    simpa only [Int.cast_neg, Int.cast_min, Int.cast_natCast, taylorCoeff, Int.cast_zero, taylor_zero] using
      ratValAtLeast_evenBasis_taylor p i hi 0 (2*a) :
      RatValAtLeast p (((-min ((2*a : ℕ) : ℤ) ((2*i/p : ℕ) : ℤ)) : ℤ) : ℚ)
        ((evenBasis i).coeff (2*a)))
  exact valAtLeast_mono h (neg_le_neg (min_le_right _ _))

end OddZetaFour.G46.Arithmetic

