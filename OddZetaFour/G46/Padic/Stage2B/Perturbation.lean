import OddZetaFour.G46.Padic.Stage2B.Reciprocal
import OddZetaFour.G46.Padic.LocalExpansion

/-! Finite scaled harmonic and zeta multipliers at a collision pair. -/

noncomputable section
set_option autoImplicit false

namespace OddZetaFour.G46.Padic

open Finset OddZetaSix Polynomial
open scoped Polynomial

private theorem polyInSubring_sum {ι : Type*} (S : Subring ℚ)
    (s : Finset ι) {f : ι → ℚ[X]} (hf : ∀ i ∈ s, PolyInSubring S (f i)) :
    PolyInSubring S (∑ i ∈ s, f i) := by
  intro j
  rw [finsetSum_coeff]
  exact S.sum_mem fun i hi => hf i hi j

private theorem one_integral (S : Subring ℚ) : PolyInSubring S 1 := by
  simpa only [C_1] using polyInSubring_C S.one_mem

private theorem X_sub_one_integral (S : Subring ℚ) :
    PolyInSubring S (X-1 : ℚ[X]) :=
  polyInSubring_sub polyInSubring_X (one_integral S)

private theorem monomial_integral {S : Subring ℚ} (j : ℕ) {a : ℚ} (ha : a ∈ S) :
    PolyInSubring S (monomial j a) := by
  rw [← C_mul_X_pow_eq_monomial]
  exact polyInSubring_mul (polyInSubring_C ha) (polyInSubring_pow polyInSubring_X j)

/-- The signed coefficient of the unmatched harmonic multiplier at degree j. -/
def collisionUnmatchedCoeff (p j : ℕ) : ℚ :=
  -(2*((j+4).choose 4 : ℚ)*harmonicInverseSum p (j+5))

/-- The unmatched multiplier after replacing the variable by `p v`. -/
def collisionUnmatchedScaled (p d : ℕ) : ℚ[X] :=
  ∑ j ∈ range d, monomial j (collisionUnmatchedCoeff p j * (p : ℚ)^j)

/-- Remove the extra factor p supplied by the complete harmonic interval. -/
def collisionUnmatchedNormalized (p d : ℕ) : ℚ[X] :=
  ∑ j ∈ range d, monomial j ((collisionUnmatchedCoeff p j / (p : ℚ)) * (p : ℚ)^j)

theorem collisionUnmatchedScaled_factor (p d : ℕ) (hp : p ≠ 0) :
    collisionUnmatchedScaled p d = C (p : ℚ) * collisionUnmatchedNormalized p d := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [collisionUnmatchedScaled, collisionUnmatchedNormalized, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [C_mul_monomial]
  congr 1
  field_simp

theorem collisionUnmatchedNormalized_integral (p d : ℕ) [Fact p.Prime] (hd : d+5 ≤ p-1) :
    PolyInSubring (sixGateIntegralRing p) (collisionUnmatchedNormalized p d) := by
  apply polyInSubring_sum
  intro j hj
  have hj' := mem_range.mp hj
  obtain ⟨y,hy,he⟩ := harmonic_multiplier_coeff_prime_mul p j (by omega)
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply monomial_integral
  apply (sixGateIntegralRing p).mul_mem _ ((sixGateIntegralRing p).pow_mem (natCast_mem _ _) j)
  have hdiv : collisionUnmatchedCoeff p j / (p : ℚ) = -y := by
    rw [collisionUnmatchedCoeff, he]
    field_simp
  rw [hdiv]
  exact (sixGateIntegralRing p).neg_mem hy

/-- The matched zeta difference after dividing by its explicit `p^(ℓ+4)`. -/
def collisionZetaShape (ℓ : ℕ) : ℚ[X] :=
  C (2*((ℓ+3).choose 4 : ℚ)) * (X^(ℓ-1) - (X-1)^(ℓ-1))

theorem collisionZetaShape_integral (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :
    PolyInSubring (sixGateIntegralRing p) (collisionZetaShape ℓ) := by
  refine polyInSubring_mul (polyInSubring_C ?_) ?_
  · exact (sixGateIntegralRing p).mul_mem (natCast_mem _ 2) (natCast_mem _ _)
  · exact polyInSubring_sub (polyInSubring_pow polyInSubring_X _)
      (polyInSubring_pow (X_sub_one_integral _) _)

/-- Substitution `x=p v` in the original matched zeta numerator. -/
theorem dilateJet_collisionZeta (p ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    dilateJet p
      (C (2*((ℓ+3).choose 4 : ℚ)) * X^5 * (X^(ℓ-1) - (X-C (p : ℚ))^(ℓ-1))) =
      C ((p : ℚ)^(ℓ+4)) * X^5 * collisionZetaShape ℓ := by
  simp only [dilateJet, mul_comp, C_comp, pow_comp, X_comp, sub_comp]
  rw [show C (p : ℚ) * X - C (p : ℚ) = C (p : ℚ) * (X-1) by ring]
  simp only [mul_pow, ← C_pow]
  have hexp : ℓ+4 = 5+(ℓ-1) := by omega
  rw [hexp, pow_add]
  unfold collisionZetaShape
  simp only [C_mul]
  ring

private def collisionZetaTerm (p ℓ : ℕ) (u : ℚ) : ℚ[X] :=
  C (u * (p : ℚ)^(ℓ-2)) * collisionZetaShape ℓ

theorem collisionZetaTerm_factor (p ℓ : ℕ) (u : ℚ) (hℓ : 2 ≤ ℓ) :
    C (u * (p : ℚ)^(ℓ+4)) * collisionZetaShape ℓ =
      C ((p : ℚ)^6) * collisionZetaTerm p ℓ u := by
  have hexp : ℓ+4 = 6+(ℓ-2) := by omega
  have hscalar : u * (p : ℚ)^(ℓ+4) = (p : ℚ)^6 * (u * (p : ℚ)^(ℓ-2)) := by
    rw [hexp, pow_add]
    ring
  rw [collisionZetaTerm, ← mul_assoc, ← C_mul, hscalar]

private theorem collisionZetaTerm_integral (p ℓ : ℕ) [Fact p.Prime] {u : ℚ}
    (hu : u ∈ sixGateIntegralRing p) :
    PolyInSubring (sixGateIntegralRing p) (collisionZetaTerm p ℓ u) :=
  polyInSubring_mul (polyInSubring_C ((sixGateIntegralRing p).mul_mem hu
    ((sixGateIntegralRing p).pow_mem (natCast_mem _ _) _))) (collisionZetaShape_integral p ℓ)

/-- The correction in the numerator with common denominator `(X-1)^(m+5)`,
after removing the common `p^6`. The two remaining factors of degree five
come from the residue coordinate and clearing `(X-1)^5`. -/
def collisionCorrection (p d : ℕ) (q : Fin 4 → ℚ) : ℚ[X] :=
  (X-1)^5 * X^5 * (collisionUnmatchedNormalized p d +
    ∑ j : Fin 4, collisionZetaTerm p (3+2*j.val) (q j))

theorem collisionCorrection_integral (p d : ℕ) [Fact p.Prime] (q : Fin 4 → ℚ)
    (hq : ∀ j, q j ∈ sixGateIntegralRing p) (hd : d+5 ≤ p-1) :
    PolyInSubring (sixGateIntegralRing p) (collisionCorrection p d q) := by
  apply polyInSubring_mul
    (polyInSubring_mul (polyInSubring_pow (X_sub_one_integral _) 5)
      (polyInSubring_pow polyInSubring_X 5))
  apply polyInSubring_add (collisionUnmatchedNormalized_integral p d hd)
  exact polyInSubring_sum _ _ (fun j _ => collisionZetaTerm_integral p _ (hq j))

theorem collisionCorrection_zero (p d : ℕ) (q : Fin 4 → ℚ) :
    (collisionCorrection p d q).coeff 0 = 0 := by
  change constantCoeff (collisionCorrection p d q) = 0
  simp only [collisionCorrection, map_mul, map_pow]
  simp

/-- The actual four-slot formula, with no truncation of the rational
specialization values. -/
theorem collisionCorrection_factor (p d : ℕ) (q : Fin 4 → ℚ) (hp : p ≠ 0) :
    C ((p : ℚ)^6) * collisionCorrection p d q =
      (X-1)^5 * X^5 * (C ((p : ℚ)^5) * collisionUnmatchedScaled p d +
        ∑ j : Fin 4,
          C (q j * (p : ℚ)^((3+2*j.val)+4)) * collisionZetaShape (3+2*j.val)) := by
  rw [collisionCorrection, collisionUnmatchedScaled_factor p d hp]
  have hz (j : Fin 4) :
      C (q j * (p : ℚ)^((3+2*j.val)+4)) * collisionZetaShape (3+2*j.val) =
        C ((p : ℚ)^6) * collisionZetaTerm p (3+2*j.val) (q j) :=
    collisionZetaTerm_factor p _ _ (by omega)
  simp_rw [hz]
  rw [← mul_sum]
  have hpow : C ((p : ℚ)^5) * C (p : ℚ) = C ((p : ℚ)^6) := by
    rw [← C_mul]
    exact congrArg C (pow_succ (p : ℚ) 5).symm
  rw [← mul_assoc (C ((p : ℚ)^5)) (C (p : ℚ)), hpow]
  ring

/-- Supply the head and finite reciprocal estimates after normalizing the
far numerator and denominator of a collision class. -/
theorem normalizedCollisionJet_fourSlots (p : ℕ) [Fact p.Prime] (c : CollisionCase)
    {N D : ℚ[X]} (hN : PolyInSubring (sixGateIntegralRing p) N)
    (hD : PolyInSubring (sixGateIntegralRing p) D)
    (hN0 : N.coeff 0 = 1) (hD0 : D.coeff 0 = 1) (q : Fin 4 → ℚ)
    (hq : ∀ j, q j ∈ sixGateIntegralRing p) (hlarge : 79 ≤ p) :
    ∃ g v w : ℕ → ℚ,
      TruncatedInverse c.dim (collisionHeadJet p c N D (collisionCorrection p c.dim q)).coeff g ∧
      ReciprocalExpansion p c g v w ∧ (∀ j : ℕ, AtLeast p (j : ℤ) (v j)) ∧
      (∀ j : ℕ, w j ∈ sixGateIntegralRing p) ∧ v 0 = 1 := by
  have hdim : c.dim + 5 ≤ p-1 := by
    cases c <;> simp [CollisionCase.dim, CollisionCase.q] <;> omega
  exact normalizedCollisionJet p c hN hD (collisionCorrection_integral p c.dim q hq hdim)
    hN0 hD0 (collisionCorrection_zero p c.dim q)

end OddZetaFour.G46.Padic
