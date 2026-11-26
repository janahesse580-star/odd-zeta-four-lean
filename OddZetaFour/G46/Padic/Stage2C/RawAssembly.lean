import OddZetaFour.G46.Padic.Stage2B.CollisionCombine
import OddZetaFour.G46.Padic.Stage2B.CollisionRawReduction
import OddZetaFour.G46.Padic.Stage2B.WindowFromFolds

/-! The common Laurent coefficient written in the coordinates of the actual kernel. -/

noncomputable section
open Polynomial OddZetaSix

namespace OddZetaFour.G46.Padic

/-- Combine the two endpoint quotients and the two ordinary multipliers.
The unscaled numerator used by the residue formulas has had p^6 removed. -/
theorem collisionRawLocalQuotient_eq_four_terms (n : ℕ) [hp : Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (ha : 16*n < r.val) (q : Fin 4 → ℚ) (f g : ℚ[X]) :
    let p := windowPrime n
    let c := collisionCaseAt n r.val
    let x := -(collisionCenterAddress n r.val : ℚ)
    let A := taylor x (pairTestNumerator n (normalization n/(p : ℚ)^6) f g)
    let D := taylor x (collisionRawDenominator n r.val) * (X-C (p : ℚ))^c.m
    let Q := (X-C (p : ℚ))^5
    let a := (windowLift n r : ℚ)
    collisionRawLocalQuotient n r.val q (taylor a f) (taylor a g) =
      (p : ℚ)^6 * (localQuotient A D (c.q+4) + localQuotient A (D*Q) (c.q-1) +
        localQuotient (A*collisionUnmatchedRaw p c.dim) D (c.q-1) +
        localQuotient (A*(∑ j : Fin 4, C (q j)*collisionRawZeta p (3+2*j.val))) D (c.q-1)) := by
  let p := windowPrime n
  let c := collisionCaseAt n r.val
  let x := -(collisionCenterAddress n r.val : ℚ)
  let a := (windowLift n r : ℚ)
  let κ := normalization n/(p : ℚ)^6
  let A := taylor x (pairTestNumerator n κ f g)
  let D₀ := taylor x (collisionRawDenominator n r.val)
  let D := D₀ * (X-C (p : ℚ))^c.m
  let Q := (X-C (p : ℚ))^5
  let U := collisionUnmatchedRaw p c.dim
  let T := ∑ j : Fin 4, C (q j)*collisionRawZeta p (3+2*j.val)
  let N := taylor x (numerator n)*taylor a f*taylor a g
  have hr : r.val ≤ 39*n/2 := by have := r.isLt; omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hx : a = (r.val : ℚ)-(p : ℚ) := by simp [a,windowLift,p]
  have haD : D₀.coeff 0 ≠ 0 := by
    rw [show D₀.coeff 0 = (collisionRawDenominator n r.val).eval x by simp [D₀,taylor_coeff_zero]]
    exact (collisionRawDenominator_eval_unit hr ha).1
  have hpow (s : ℕ) : ((X-C (p : ℚ))^s).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,eval_sub,eval_X,eval_C,zero_sub]
    exact pow_ne_zero _ (neg_ne_zero.mpr hp0)
  have hD : D.coeff 0 ≠ 0 := by
    change (D₀ * (X-C (p : ℚ))^c.m).coeff 0 ≠ 0
    rw [mul_coeff_zero]
    exact mul_ne_zero haD (hpow _)
  have hA : A = C κ*N := by
    change taylor x (pairTestNumerator n κ f g) = _
    rw [pairTestNumerator,taylor_mul,taylor_mul,taylor_C,collisionTaylor_centered_tests hr f g,← hx]
    simp only [N,mul_assoc]
  have hκ : normalization n = (p : ℚ)^6*κ := by dsimp [κ]; field_simp
  have hq : 0 < c.q := by cases c <;> decide
  have hdim : c.dim-1 = c.q+4 := by unfold CollisionCase.dim; omega
  have hden : D₀*(X-C (p : ℚ))^(c.m+5) = D*Q := by rw [pow_add,← mul_assoc]
  have hshape : collisionRawShape p c.dim q = Q+X^5+Q*X^5*(U+T) := rfl
  have hordinary : localQuotient (A*(U+T)) D (c.q-1) =
      localQuotient (A*U) D (c.q-1) + localQuotient (A*T) D (c.q-1) := by
    rw [mul_add,localQuotient_add]
  have hjoin := collision_localQuotient_combine A D Q (U+T) c.q hq hD (hpow 5)
  rw [hordinary,← add_assoc] at hjoin
  change normalization n *
    localQuotient (N*collisionRawShape p c.dim q) (D₀*(X-C (p : ℚ))^(c.m+5)) (c.dim-1) =
      (p : ℚ)^6 * (localQuotient A D (c.q+4) + localQuotient A (D*Q) (c.q-1) +
        localQuotient (A*U) D (c.q-1) + localQuotient (A*T) D (c.q-1))
  have hprod : A*collisionRawShape p c.dim q = C κ*(N*collisionRawShape p c.dim q) := by
    rw [hA,mul_assoc]
  rw [hden,hdim,hjoin,← hshape,hprod,localQuotient_C_mul,← mul_assoc,← hκ]

end OddZetaFour.G46.Padic
