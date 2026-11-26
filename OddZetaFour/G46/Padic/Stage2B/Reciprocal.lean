import OddZetaFour.G46.Padic.LocalBlocks

/-! Finite coefficient algebra for the collision head and its reciprocal. -/

noncomputable section
set_option autoImplicit false

namespace OddZetaFour.G46.Padic

open Finset Polynomial OddZetaSix
open scoped Polynomial

private def jetIdeal (d : ℕ) : Ideal ℚ[X] :=
  Ideal.span {X ^ d}

private def jetMap (d : ℕ) : ℚ[X] →+* ℚ[X] ⧸ jetIdeal d :=
  Ideal.Quotient.mk (jetIdeal d)

private theorem jetMap_eq_iff {d : ℕ} {A B : ℚ[X]} :
    jetMap d A = jetMap d B ↔ X ^ d ∣ A - B := by
  change Ideal.Quotient.mk (jetIdeal d) A = Ideal.Quotient.mk (jetIdeal d) B ↔ _
  rw [Ideal.Quotient.eq, jetIdeal, Ideal.mem_span_singleton]

private theorem coeff_eq_of_jetMap_eq {d : ℕ} {A B : ℚ[X]}
    (h : jetMap d A = jetMap d B) {j : ℕ} (hj : j < d) :
    A.coeff j = B.coeff j := by
  exact sub_eq_zero.mp (by
    simpa only [coeff_sub] using X_pow_dvd_iff.mp (jetMap_eq_iff.mp h) j hj)

/-- Substitute `u X` for the jet variable. -/
def dilateJet (u : ℚ) (A : ℚ[X]) : ℚ[X] :=
  A.comp (C u * X)

theorem dilateJet_coeff (u : ℚ) (A : ℚ[X]) (j : ℕ) :
    (dilateJet u A).coeff j = A.coeff j * u ^ j :=
  comp_C_mul_X_coeff

private theorem dilateJet_mul (u : ℚ) (A B : ℚ[X]) :
    dilateJet u (A*B) = dilateJet u A * dilateJet u B :=
  mul_comp _ _ _

private theorem jetMap_dilate (u : ℚ) {d : ℕ} {A B : ℚ[X]}
    (h : jetMap d A = jetMap d B) :
    jetMap d (dilateJet u A) = jetMap d (dilateJet u B) := by
  apply jetMap_eq_iff.mpr
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub, dilateJet_coeff, dilateJet_coeff, coeff_eq_of_jetMap_eq h hj, sub_self]

private theorem one_in_subring (S : Subring ℚ) : PolyInSubring S 1 := by
  simpa only [C_1] using polyInSubring_C S.one_mem

private theorem dilateJet_integral {p : ℕ} [Fact p.Prime] {A : ℚ[X]}
    (hA : PolyInSubring (sixGateIntegralRing p) A) :
    PolyInSubring (sixGateIntegralRing p) (dilateJet p A) :=
  polyInSubring_comp hA
    (polyInSubring_mul (polyInSubring_C (natCast_mem _ _)) polyInSubring_X)

theorem dilateJet_weighted {p : ℕ} [Fact p.Prime] {A : ℚ[X]}
    (hA : PolyInSubring (sixGateIntegralRing p) A) (j : ℕ) :
    AtLeast p (j : ℤ) ((dilateJet p A).coeff j) := by
  rw [dilateJet_coeff]
  simpa using atLeast_mul (atLeast_of_integral p (hA j))
    (atLeast_prime_zpow p (j : ℤ))

/-- The finite inverse of a polynomial with invertible constant coefficient. -/
def inverseJet (d : ℕ) (A : ℚ[X]) : ℚ[X] :=
  truncatedQuotient 1 A d

private theorem jetMap_mul_inverseJet (d : ℕ) {A : ℚ[X]} (hA0 : A.coeff 0 ≠ 0) :
    jetMap d A * jetMap d (inverseJet d A) = 1 := by
  have h := jetMap_eq_iff.mpr (truncatedQuotient_dvd 1 A hA0 d)
  simpa only [map_one, map_mul, inverseJet] using h.symm

theorem inverseJet_integral {p : ℕ} [Fact p.Prime] (d : ℕ) {A : ℚ[X]}
    (hA : PolyInSubring (sixGateIntegralRing p) A)
    (hAInv : (A.coeff 0)⁻¹ ∈ sixGateIntegralRing p) :
    PolyInSubring (sixGateIntegralRing p) (inverseJet d A) :=
  truncatedQuotient_in_subring (one_in_subring _) hA hAInv d

/-- The normalized far-factor quotient evaluated at `p v`, to order `d`. -/
def farFactorJet (d : ℕ) (p : ℕ) (N D : ℚ[X]) : ℚ[X] :=
  dilateJet p (N * inverseJet d D)

theorem farFactorJet_zero {d p : ℕ} {N D : ℚ[X]} (hd : 0 < d)
    (hN : N.coeff 0 = 1) (hD : D.coeff 0 = 1) :
    (farFactorJet d p N D).coeff 0 = 1 := by
  rw [farFactorJet, dilateJet_coeff, pow_zero, mul_one, mul_coeff_zero, inverseJet,
    truncatedQuotient_coeff_zero 1 D hd, hN, hD]
  simp

theorem farFactorJet_weighted (d p : ℕ) [Fact p.Prime] {N D : ℚ[X]}
    (hN : PolyInSubring (sixGateIntegralRing p) N)
    (hD : PolyInSubring (sixGateIntegralRing p) D)
    (hD0 : D.coeff 0 = 1) (j : ℕ) :
    AtLeast p (j : ℤ) ((farFactorJet d p N D).coeff j) := by
  apply dilateJet_weighted
  apply polyInSubring_mul hN (inverseJet_integral d hD ?_)
  rw [hD0, inv_one]
  exact (sixGateIntegralRing p).one_mem

private theorem farFactorJet_integral (d p : ℕ) [Fact p.Prime] {N D : ℚ[X]}
    (hN : PolyInSubring (sixGateIntegralRing p) N)
    (hD : PolyInSubring (sixGateIntegralRing p) D)
    (hD0 : D.coeff 0 = 1) :
    PolyInSubring (sixGateIntegralRing p) (farFactorJet d p N D) := by
  intro j
  apply atLeast_integral p
  exact atLeast_weaken (by positivity) (farFactorJet_weighted d p hN hD hD0 j)

private theorem jetMap_farFactorJet_mul (d p : ℕ) {N D : ℚ[X]}
    (hN : N.coeff 0 ≠ 0) (hD : D.coeff 0 ≠ 0) :
    jetMap d (farFactorJet d p N D) * jetMap d (farFactorJet d p D N) = 1 := by
  let φ := jetMap d
  have h : φ ((N * inverseJet d D) * (D * inverseJet d N)) = φ 1 := by
    simp only [map_mul, map_one]
    calc
      _ = (φ N * φ (inverseJet d N)) * (φ D * φ (inverseJet d D)) := by ring
      _ = _ := by
        rw [show φ N * φ (inverseJet d N) = 1 from jetMap_mul_inverseJet d hN,
          show φ D * φ (inverseJet d D) = 1 from jetMap_mul_inverseJet d hD, one_mul]
  have h' := jetMap_dilate (p : ℚ) h
  rw [dilateJet_mul, map_mul, show dilateJet (p : ℚ) 1 = 1 by simp [dilateJet], map_one] at h'
  exact h'

def collisionDenominator (c : CollisionCase) : ℚ[X] :=
  (X-1)^(c.m+5)

def collisionNumerator (p : ℕ) (R : ℚ[X]) : ℚ[X] :=
  canonicalDenominator + C ((p : ℚ)^6) * R

/-- The normalized collision jet for the far quotient `N/D`.
The common denominator of the corrected rational shape is `(X-1)^(m+5)`. -/
def collisionHeadJet (p : ℕ) (c : CollisionCase) (N D R : ℚ[X]) : ℚ[X] :=
  farFactorJet c.dim p N D * collisionNumerator p R * inverseJet c.dim (collisionDenominator c)

private def collisionInverseError (p : ℕ) (c : CollisionCase) (v R : ℚ[X]) : ℚ[X] :=
  -(v * inverseJet c.dim (collisionNumerator p R) * R * canonicalReciprocal c)

private def collisionInverseJet (p : ℕ) (c : CollisionCase) (v R : ℚ[X]) : ℚ[X] :=
  canonicalReciprocal c * v + C ((p : ℚ)^6) * collisionInverseError p c v R

private theorem X_sub_one_integral (p : ℕ) [Fact p.Prime] :
    PolyInSubring (sixGateIntegralRing p) (X-1 : ℚ[X]) :=
  polyInSubring_sub polyInSubring_X (one_in_subring _)

private theorem collisionNumerator_integral {p : ℕ} [Fact p.Prime] {R : ℚ[X]}
    (hR : PolyInSubring (sixGateIntegralRing p) R) :
    PolyInSubring (sixGateIntegralRing p) (collisionNumerator p R) :=
  polyInSubring_add
    (polyInSubring_add (polyInSubring_pow (X_sub_one_integral p) 5)
      (polyInSubring_pow polyInSubring_X 5))
    (polyInSubring_mul (polyInSubring_C ((sixGateIntegralRing p).pow_mem (natCast_mem _ _) 6)) hR)

private theorem collisionNumerator_zero (p : ℕ) {R : ℚ[X]} (hR0 : R.coeff 0 = 0) :
    (collisionNumerator p R).coeff 0 = -1 := by
  change constantCoeff (collisionNumerator p R) = -1
  simp only [collisionNumerator, canonicalDenominator, map_add, map_sub, map_mul, map_pow, map_one]
  norm_num [constantCoeff_apply, hR0]

private theorem collisionDenominator_zero_ne (c : CollisionCase) :
    (collisionDenominator c).coeff 0 ≠ 0 := by
  have h : (collisionDenominator c).coeff 0 = (-1 : ℚ) ^ (c.m+5) := by
    change constantCoeff ((X-1 : ℚ[X])^(c.m+5)) = _
    simp only [map_pow, map_sub, map_one]
    simp [constantCoeff_apply]
  rw [h]
  exact pow_ne_zero _ (by norm_num)

/-- The normalized head is the quotient by the entire scaled denominator.
This congruence identifies it with a coefficient expansion of the kernel. -/
theorem collisionHeadJet_spec (p : ℕ) (c : CollisionCase) {N D R : ℚ[X]}
    (hD0 : D.coeff 0 ≠ 0) :
    X ^ c.dim ∣ dilateJet p N * collisionNumerator p R -
      (dilateJet p D * collisionDenominator c) * collisionHeadJet p c N D R := by
  let φ := jetMap c.dim
  let F := collisionDenominator c
  let E := collisionNumerator p R
  have hF : φ F * φ (inverseJet c.dim F) = 1 :=
    jetMap_mul_inverseJet c.dim (collisionDenominator_zero_ne c)
  have hD' : φ (D * inverseJet c.dim D) = φ 1 := by
    simp only [map_mul, map_one]
    exact jetMap_mul_inverseJet c.dim hD0
  have hD := jetMap_dilate (p : ℚ) hD'
  rw [dilateJet_mul, map_mul, show dilateJet (p : ℚ) 1 = 1 by simp [dilateJet], map_one] at hD
  apply jetMap_eq_iff.mp
  change φ (dilateJet p N * E) =
    φ ((dilateJet p D * F) * (dilateJet p (N * inverseJet c.dim D) * E * inverseJet c.dim F))
  simp only [map_mul, dilateJet_mul]
  symm
  calc
    _ = (φ (dilateJet p N) * φ E) *
        ((φ (dilateJet p D) * φ (dilateJet p (inverseJet c.dim D))) *
          (φ F * φ (inverseJet c.dim F))) := by ring
    _ = _ := by rw [hD, hF]; simp

theorem collisionHeadJet_unique (p : ℕ) (c : CollisionCase) {N D R T : ℚ[X]}
    (hD0 : D.coeff 0 ≠ 0)
    (h : X ^ c.dim ∣ dilateJet p N * collisionNumerator p R -
      (dilateJet p D * collisionDenominator c) * T)
    {j : ℕ} (hj : j < c.dim) :
    T.coeff j = (collisionHeadJet p c N D R).coeff j := by
  let M := dilateJet p D * collisionDenominator c
  have hM : M.coeff 0 ≠ 0 := by
    dsimp only [M]
    rw [mul_coeff_zero, dilateJet_coeff, pow_zero, mul_one]
    exact mul_ne_zero hD0 (collisionDenominator_zero_ne c)
  have hdvd := dvd_sub (collisionHeadJet_spec p c (N := N) (R := R) hD0) h
  have hsplit :
      (dilateJet p N * collisionNumerator p R - M * collisionHeadJet p c N D R) -
        (dilateJet p N * collisionNumerator p R - M*T) =
          M*(T-collisionHeadJet p c N D R) := by ring
  change X ^ c.dim ∣
      (dilateJet p N * collisionNumerator p R - M * collisionHeadJet p c N D R) -
        (dilateJet p N * collisionNumerator p R - M*T) at hdvd
  rw [hsplit] at hdvd
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using coeff_eq_of_X_pow_dvd_mul hM hdvd j hj)

private theorem collisionInverseError_integral (p : ℕ) [Fact p.Prime] (c : CollisionCase)
    {v R : ℚ[X]} (hv : PolyInSubring (sixGateIntegralRing p) v)
    (hR : PolyInSubring (sixGateIntegralRing p) R) (hR0 : R.coeff 0 = 0) :
    PolyInSubring (sixGateIntegralRing p) (collisionInverseError p c v R) := by
  have hC : ((collisionNumerator p R).coeff 0)⁻¹ ∈ sixGateIntegralRing p := by
    rw [collisionNumerator_zero p hR0, inv_neg, inv_one]
    exact (sixGateIntegralRing p).neg_mem (sixGateIntegralRing p).one_mem
  intro j
  rw [collisionInverseError, coeff_neg]
  exact (sixGateIntegralRing p).neg_mem
    ((polyInSubring_mul (polyInSubring_mul (polyInSubring_mul hv
      (inverseJet_integral c.dim (collisionNumerator_integral hR) hC)) hR)
        (canonicalReciprocal_integral p c)) j)

private theorem jetMap_collisionHead_mul (p : ℕ) (c : CollisionCase) {N D R : ℚ[X]}
    (hN0 : N.coeff 0 ≠ 0) (hD0 : D.coeff 0 ≠ 0) (hR0 : R.coeff 0 = 0) :
    jetMap c.dim (collisionHeadJet p c N D R *
      collisionInverseJet p c (farFactorJet c.dim p D N) R) = 1 := by
  let φ := jetMap c.dim
  let F := collisionDenominator c
  let E := collisionNumerator p R
  let s := φ (C ((p : ℚ)^6))
  let v := farFactorJet c.dim p D N
  let u := farFactorJet c.dim p N D
  let C₀ := canonicalReciprocal c
  have hF : φ F * φ (inverseJet c.dim F) = 1 :=
    jetMap_mul_inverseJet c.dim (collisionDenominator_zero_ne c)
  have hE : φ E * φ (inverseJet c.dim E) = 1 :=
    jetMap_mul_inverseJet c.dim (by rw [collisionNumerator_zero p hR0]; norm_num)
  have hC : φ F = φ canonicalDenominator * φ C₀ :=
    (jetMap_eq_iff.mpr (canonicalReciprocal_congruence c)).trans (map_mul φ _ _)
  have hErw : φ E = φ canonicalDenominator + s * φ R := by
    simp only [E, s, collisionNumerator, map_mul, map_add]
  have hψ :
      φ E * φ (collisionInverseJet p c v R) = φ F * φ v := by
    change φ E * φ (C₀ * v + C ((p : ℚ)^6) *
      (-(v * inverseJet c.dim E * R * C₀))) = φ F * φ v
    simp only [map_add, map_mul, map_neg]
    change φ E * (φ C₀ * φ v + s *
      (-(φ v * φ (inverseJet c.dim E) * φ R * φ C₀))) = φ F * φ v
    calc
      _ = (φ E * φ C₀ - s * φ R * φ C₀ * (φ E * φ (inverseJet c.dim E))) * φ v := by ring
      _ = _ := by rw [hE, hErw, hC]; ring
  change φ (u * E * inverseJet c.dim F * collisionInverseJet p c v R) = 1
  simp only [map_mul]
  calc
    _ = (φ u * φ (inverseJet c.dim F)) * (φ E * φ (collisionInverseJet p c v R)) := by ring
    _ = (φ u * φ v) * (φ F * φ (inverseJet c.dim F)) := by rw [hψ]; ring
    _ = 1 := by
      rw [show φ u * φ v = 1 from jetMap_farFactorJet_mul c.dim p hN0 hD0, hF, one_mul]

/-- The finite normalized collision reciprocal. The input error is any
integral polynomial with zero constant term after factoring out `p^6`. -/
theorem normalizedCollisionJet (p : ℕ) [Fact p.Prime] (c : CollisionCase)
    {N D R : ℚ[X]} (hN : PolyInSubring (sixGateIntegralRing p) N)
    (hD : PolyInSubring (sixGateIntegralRing p) D)
    (hR : PolyInSubring (sixGateIntegralRing p) R)
    (hN0 : N.coeff 0 = 1) (hD0 : D.coeff 0 = 1) (hR0 : R.coeff 0 = 0) :
    ∃ g v w : ℕ → ℚ,
      TruncatedInverse c.dim (collisionHeadJet p c N D R).coeff g ∧
      ReciprocalExpansion p c g v w ∧
      (∀ j : ℕ, AtLeast p (j : ℤ) (v j)) ∧
      (∀ j : ℕ, w j ∈ sixGateIntegralRing p) ∧ v 0 = 1 := by
  let V := farFactorJet c.dim p D N
  let G := collisionInverseJet p c V R
  let W := collisionInverseError p c V R
  refine ⟨G.coeff, V.coeff, W.coeff, ?_, ?_,
    farFactorJet_weighted c.dim p hD hN hN0,
    collisionInverseError_integral p c (farFactorJet_integral c.dim p hD hN hN0) hR hR0,
    farFactorJet_zero (by cases c <;> decide) hD0 hN0⟩
  · intro j hj
    have ht : jetMap c.dim (collisionHeadJet p c N D R * G) = jetMap c.dim 1 := by
      rw [map_one]
      exact jetMap_collisionHead_mul p c (by rw [hN0]; norm_num)
        (by rw [hD0]; norm_num) hR0
    have he := coeff_eq_of_jetMap_eq ht hj
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at he
    exact he
  · intro j _
    change (canonicalReciprocal c * V + C ((p : ℚ)^6) * W).coeff j = _
    rw [coeff_add, coeff_C_mul, mul_comm (canonicalReciprocal c) V, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [mul_comm]

end OddZetaFour.G46.Padic
