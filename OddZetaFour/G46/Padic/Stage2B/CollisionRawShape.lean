import OddZetaFour.G46.Padic.Stage2B.Perturbation

/-! Exact rescaling of the unnormalized finite collision multiplier. -/

noncomputable section
set_option autoImplicit false

namespace OddZetaFour.G46.Padic

open Finset Polynomial
open scoped Polynomial

def collisionUnmatchedRaw (p d : ℕ) : ℚ[X] :=
  ∑ j ∈ range d, monomial j (collisionUnmatchedCoeff p j)

theorem dilateJet_collisionUnmatchedRaw (p d : ℕ) :
    dilateJet p (collisionUnmatchedRaw p d) = collisionUnmatchedScaled p d := by
  ext k
  rw [dilateJet_coeff, collisionUnmatchedRaw, collisionUnmatchedScaled,
    finsetSum_coeff, finsetSum_coeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_monomial, coeff_monomial]
  split_ifs with h
  · rw [h]
  · simp

theorem dilateJet_shiftedPower (p d : ℕ) :
    dilateJet p ((X-C (p : ℚ))^d) = C ((p : ℚ)^d) * (X-1)^d := by
  simp only [dilateJet, pow_comp, sub_comp, C_comp, X_comp]
  rw [show C (p : ℚ) * X - C (p : ℚ) = C (p : ℚ)*(X-1) by ring, mul_pow, C_pow]

private theorem dilateJet_powerX (p d : ℕ) :
    dilateJet p (X^d) = C ((p : ℚ)^d) * X^d := by
  simp only [dilateJet, pow_comp, X_comp, mul_pow, C_pow]

def collisionRawZeta (p ℓ : ℕ) : ℚ[X] :=
  C (2*((ℓ+3).choose 4 : ℚ)) * (X^(ℓ-1) - (X-C (p : ℚ))^(ℓ-1))

private theorem dilateJet_collisionRawZeta (p ℓ : ℕ) :
    dilateJet p (collisionRawZeta p ℓ) = C ((p : ℚ)^(ℓ-1)) * collisionZetaShape ℓ := by
  unfold collisionRawZeta collisionZetaShape
  have hmul (a b : ℚ[X]) : dilateJet p (a*b) = dilateJet p a*dilateJet p b := by
    simp [dilateJet, mul_comp]
  have hsub (a b : ℚ[X]) : dilateJet p (a-b) = dilateJet p a-dilateJet p b := by
    simp [dilateJet, sub_comp]
  rw [hmul, hsub, dilateJet_powerX, dilateJet_shiftedPower]
  simp only [dilateJet, C_comp]
  ring

/-- Common numerator of the collision multiplier before `x=p v`. -/
def collisionRawShape (p d : ℕ) (q : Fin 4 → ℚ) : ℚ[X] :=
  (X-C (p : ℚ))^5 + X^5 + (X-C (p : ℚ))^5 * X^5 *
    (collisionUnmatchedRaw p d +
      ∑ j : Fin 4, C (q j) * collisionRawZeta p (3+2*j.val))

theorem dilateJet_collisionRawShape (p d : ℕ) (q : Fin 4 → ℚ) (hp : p ≠ 0) :
    dilateJet p (collisionRawShape p d q) =
      C ((p : ℚ)^5) * collisionNumerator p (collisionCorrection p d q) := by
  have hadd (a b : ℚ[X]) : dilateJet p (a+b) = dilateJet p a+dilateJet p b := by
    simp [dilateJet, add_comp]
  have hmul (a b : ℚ[X]) : dilateJet p (a*b) = dilateJet p a*dilateJet p b := by
    simp [dilateJet, mul_comp]
  have hC (a : ℚ) : dilateJet p (C a) = C a := by simp [dilateJet]
  have hsum (f : Fin 4 → ℚ[X]) : dilateJet p (∑ j, f j) = ∑ j, dilateJet p (f j) := by
    simp [dilateJet, Polynomial.sum_comp]
  let s : ℚ[X] := C ((p : ℚ)^5)
  let Z : ℚ[X] := ∑ j : Fin 4,
    C (q j) * (C ((p : ℚ)^((3+2*j.val)-1)) * collisionZetaShape (3+2*j.val))
  have hZ : s*Z = ∑ j : Fin 4,
      C (q j * (p : ℚ)^((3+2*j.val)+4)) * collisionZetaShape (3+2*j.val) := by
    dsimp only [s,Z]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    have he : 5+((3+2*j.val)-1) = (3+2*j.val)+4 := by omega
    calc
      _ = (C (q j) * (C ((p : ℚ)^5) * C ((p : ℚ)^((3+2*j.val)-1)))) *
          collisionZetaShape (3+2*j.val) := by ring
      _ = _ := by rw [← C_mul, ← pow_add, he, ← C_mul]
  unfold collisionRawShape
  simp only [hadd, hmul, hC, hsum, dilateJet_powerX, dilateJet_shiftedPower,
    dilateJet_collisionUnmatchedRaw, dilateJet_collisionRawZeta]
  change s*(X-1)^5+s*X^5 + s*(X-1)^5*(s*X^5)*(collisionUnmatchedScaled p d+Z) =
    s * collisionNumerator p (collisionCorrection p d q)
  calc
    _ = s * (canonicalDenominator + (X-1)^5*X^5*(s*collisionUnmatchedScaled p d+s*Z)) := by
      unfold canonicalDenominator
      ring
    _ = _ := by
      rw [hZ, ← collisionCorrection_factor p d q hp]
      rfl

end OddZetaFour.G46.Padic
