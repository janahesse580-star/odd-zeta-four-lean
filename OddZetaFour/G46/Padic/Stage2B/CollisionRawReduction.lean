import OddZetaFour.G46.Padic.Stage2B.CollisionGeometry
import OddZetaFour.G46.Padic.Stage2B.CollisionRawShape
import OddZetaFour.G46.Padic.Stage2B.IsolatedJets
import OddZetaFour.G46.Padic.Stage2B.PairHarmonic

/-! Rescale the actual far factors, which appear in the raw collision residue. -/

noncomputable section
set_option autoImplicit false

namespace OddZetaFour.G46.Padic

open Polynomial OddZetaSix
open scoped Polynomial

private theorem normalizeJetFactor_split {P : ℚ[X]} (h : P.coeff 0 ≠ 0) :
    P = C (P.coeff 0) * normalizeJetFactor P := by
  rw [normalizeJetFactor, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1, one_mul]

private theorem localQuotient_const_ratio (A D : ℚ[X]) (x y : ℚ)
    (hD : D.coeff 0 ≠ 0) (hy : y ≠ 0) (j : ℕ) :
    localQuotient (C x*A) (C y*D) j = (x/y)*localQuotient A D j := by
  have h : C x*A = (C (x/y)*A)*C y := by
    rw [mul_right_comm, ← C_mul, div_mul_cancel₀ _ hy]
  rw [h, mul_comm (C y) D, localQuotient_cancel_common _ _ _ hD
    (by simpa using hy), localQuotient_C_mul]

/-- The raw coefficient of the paired collision residue in the unscaled
coordinate. The test factors F and G are Taylor polynomials at the near pole. -/
def collisionRawLocalQuotient (n r : ℕ) (q : Fin 4 → ℚ) (F G : ℚ[X]) : ℚ :=
  let p := windowPrime n
  let c := collisionCaseAt n r
  let x := -(collisionCenterAddress n r : ℚ)
  normalization n * localQuotient
    (taylor x (numerator n) * F * G * collisionRawShape p c.dim q)
    (taylor x (collisionRawDenominator n r) * (X-C (p : ℚ))^(c.m+5)) (c.dim-1)

private theorem collision_power_ratio (p : ℕ) (c : CollisionCase) (hp : (p : ℚ) ≠ 0) :
    (p : ℚ)^5 / (p : ℚ)^(c.m+5) =
      (p : ℚ)^c.base * (p : ℚ)^(c.dim-1) / (p : ℚ)^6 := by
  apply (div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)).mpr
  have hz : c.base+((c.dim-1 : ℕ) : ℤ)+((c.m+5 : ℕ) : ℤ) = 11 := by
    cases c <;> decide
  have hpwr :
      (p : ℚ)^c.base * (p : ℚ)^((c.dim-1 : ℕ) : ℤ) *
        (p : ℚ)^((c.m+5 : ℕ) : ℤ) = (p : ℚ)^(11 : ℤ) := by
    rw [← zpow_add₀ hp,← zpow_add₀ hp,hz]
  rw [← pow_add]
  simpa only [zpow_natCast, zpow_ofNat] using hpwr.symm

/-- Exact rescaling of the raw G46 collision residue to the normalized
finite coefficient used by the collision head. -/
theorem collisionRawLocalQuotient_rescale {n r : ℕ} [hp : Fact (windowPrime n).Prime]
    (hr : r ≤ 39*n/2) (ha : 16*n < r) (q : Fin 4 → ℚ) (F G : ℚ[X]) :
    collisionRawLocalQuotient n r q F G =
      collisionUnit n r * ((windowPrime n : ℚ)^(collisionCaseAt n r).base *
        (dilateJet (windowPrime n) F *
          (dilateJet (windowPrime n) G * concreteCollisionHeadJet n r q)).coeff
          ((collisionCaseAt n r).dim-1)) := by
  let p := windowPrime n
  let c := collisionCaseAt n r
  let x := -(collisionCenterAddress n r : ℚ)
  let N := collisionFarNumerator n r
  let D := collisionFarDenominator n r
  let R := collisionCorrection p c.dim q
  let F' := dilateJet p F
  let G' := dilateJet p G
  let H := concreteCollisionHeadJet n r q
  let j := c.dim-1
  let α := (numerator n).eval x
  let β := (collisionRawDenominator n r).eval x
  let U := taylor x (numerator n) * F * G * collisionRawShape p c.dim q
  let V := taylor x (collisionRawDenominator n r) * (X-C (p : ℚ))^(c.m+5)
  let S := (dilateJet p N * collisionNumerator p R) * (F' * G')
  let M := dilateJet p D * collisionDenominator c
  let T := F' * (G' * H)
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨hα,_⟩ := collisionFarNumerator_eval_unit hr ha
  obtain ⟨hβ,_⟩ := collisionRawDenominator_eval_unit hr ha
  have hα' : (taylor x (numerator n)).coeff 0 = α := by simp [α,taylor_coeff_zero]
  have hβ' : (taylor x (collisionRawDenominator n r)).coeff 0 = β := by simp [β,taylor_coeff_zero]
  have hN : taylor x (numerator n) = C α*N := by
    change _ = _ * normalizeJetFactor (taylor x (numerator n))
    rw [← hα']
    exact normalizeJetFactor_split (by rw [hα']; exact hα)
  have hD : taylor x (collisionRawDenominator n r) = C β*D := by
    change _ = _ * normalizeJetFactor (taylor x (collisionRawDenominator n r))
    rw [← hβ']
    exact normalizeJetFactor_split (by rw [hβ']; exact hβ)
  have hmul (f g : ℚ[X]) : dilateJet p (f*g) = dilateJet p f*dilateJet p g := by
    simp [dilateJet,mul_comp]
  have hC (u : ℚ) : dilateJet p (C u) = C u := by simp [dilateJet]
  have hU : dilateJet p U = C (α*(p : ℚ)^5) * S := by
    dsimp only [U,S]
    rw [hN]
    simp only [hmul, hC, dilateJet_collisionRawShape p c.dim q hp.out.ne_zero, C_mul]
    change C α * dilateJet p N * F' * G' * (C ((p : ℚ)^5) * collisionNumerator p R) = _
    ring
  have hV : dilateJet p V = C (β*(p : ℚ)^(c.m+5)) * M := by
    dsimp only [V,M]
    rw [hD]
    simp only [hmul, hC, dilateJet_shiftedPower, C_mul, collisionDenominator]
    ring
  have hD0 : D.coeff 0 = 1 := (collisionFarDenominator_properties hr ha).2
  have hM : M.coeff 0 ≠ 0 := by
    dsimp only [M]
    rw [mul_coeff_zero,dilateJet_coeff,pow_zero,mul_one,hD0,one_mul]
    change constantCoeff ((X-1 : ℚ[X])^(c.m+5)) ≠ 0
    rw [map_pow,map_sub,map_one]
    simp [constantCoeff_apply]
  have hmod : X^c.dim ∣ S-M*T := by
    have h := collisionHeadJet_spec p c (N := N) (R := R)
      (show D.coeff 0 ≠ 0 by simp [hD0])
    change X^c.dim ∣ dilateJet p N * collisionNumerator p R - M*H at h
    dsimp only [S,T]
    rw [show (dilateJet p N * collisionNumerator p R) * (F'*G') - M*(F'*(G'*H)) =
      (dilateJet p N * collisionNumerator p R - M*H)*(F'*G') by ring]
    exact dvd_mul_of_dvd_left h _
  have hj : j < c.dim := by
    have hpos : 0 < c.dim := by cases c <;> decide
    dsimp [j]
    omega
  have hquot := localQuotient_eq_coeff_of_congruence S M T hM c.dim hmod j hj
  have hscale := localQuotient_scale U V (p : ℚ) j
  change localQuotient (dilateJet p U) (dilateJet p V) j =
    localQuotient U V j*(p : ℚ)^j at hscale
  rw [hU,hV,localQuotient_const_ratio S M _ _ hM
    (mul_ne_zero hβ (pow_ne_zero _ hpq)),hquot] at hscale
  change normalization n * localQuotient U V j =
    collisionUnit n r * ((p : ℚ)^c.base * T.coeff j)
  apply (mul_right_cancel₀ (pow_ne_zero j hpq))
  rw [mul_assoc, ← hscale, ← div_mul_div_comm, collision_power_ratio p c hpq]
  change normalization n * ((α/β * ((p : ℚ)^c.base * (p : ℚ)^j / (p : ℚ)^6))*T.coeff j) =
    (normalization n/(p : ℚ)^6*(α/β))*((p : ℚ)^c.base*T.coeff j)*(p : ℚ)^j
  simp only [div_eq_mul_inv]
  ring

end OddZetaFour.G46.Padic
