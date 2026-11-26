import OddZetaFour.G46.Arithmetic.LocalBounds
import OddZetaFour.G46.Padic.Stage2B.IsolatedBridge

/-! The isolated principal Hasse term equals the full Hasse term up to
the regular isolated Laurent remainder, at arbitrary primes. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem shift_keeps_constant_floor (p : ℕ) [Fact p.Prime]
    (A : ℚ[X]) (x : ℚ) (β : ℤ) (hA : PolyWeighted p A β 0)
    (hx : x ∈ sixGateIntegralRing p) : PolyWeighted p (taylor x A) β 0 := by
  intro j
  simp only [zero_mul, sub_zero]
  rw [taylor_coeff, hasseDeriv_apply, Polynomial.sum_def, eval_finsetSum]
  apply valAtLeast_sum
  intro i _
  rw [eval_monomial]
  have hp := Padic.atLeast_of_integral p ((sixGateIntegralRing p).pow_mem hx (i-j))
  have h := valAtLeast_mul (valAtLeast_mul (valAtLeast_natCast p (i.choose j)) (hA i)) hp
  simpa only [zero_mul, sub_zero, zero_add, add_zero] using h

private theorem trunc_eq_principal_sum (m : ℕ) (u : ℕ → ℚ) :
    Padic.truncSeries m u = ∑ ℓ ∈ Icc 1 m, C (u (m-ℓ))*X^(m-ℓ) := by
  unfold Padic.truncSeries
  refine Finset.sum_bij (fun i _ => i.val+1) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_Icc.mpr ⟨by omega, i.isLt⟩
  · intro i _ j _ h
    apply Fin.ext
    omega
  · intro j hj
    have h := mem_Icc.mp hj
    exact ⟨⟨j-1, by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro i _
    rw [C_mul_X_pow_eq_monomial, show m-1-i.val = m-(i.val+1) by omega]

/-- At a nonzero resonant displacement, replacing the principal part by the
full rational function introduces only a remainder at the baseline valuation. -/
theorem isolated_principal_hasse_split (p : ℕ) [Fact p.Prime] (A D : ℚ[X])
    (m : ℕ) (x : ℚ) (β : ℤ) (hx : x ≠ 0) (hxi : x ∈ sixGateIntegralRing p)
    (hA : PolyWeighted p A β 0) (hD : PolyWeighted p D 0 0)
    (hD₀ : D.coeff 0 ≠ 0) (hD₀i : ValAtLeast p 0 (D.coeff 0)⁻¹)
    (hDx : (taylor x D).coeff 0 ≠ 0)
    (hDxi : ValAtLeast p 0 ((taylor x D).coeff 0)⁻¹) :
    ∃ e : ℚ, ValAtLeast p β e ∧
      (∑ ℓ ∈ Icc 1 m, ((ℓ+3).choose 4 : ℚ) * localQuotient A D (m-ℓ) *
        (1/x^(ℓ+4))) =
      localQuotient (taylor x A) (((X+C x)^m)*(taylor x D)) 4 + e := by
  let P := Padic.truncSeries m (localQuotient A D)
  have hP : PolyWeighted p P β 0 := by
    intro j
    change ValAtLeast p (β-0*(j : ℤ)) ((Padic.truncSeries m (localQuotient A D)).coeff j)
    rw [Padic.truncSeries_coeff]
    split_ifs
    · simpa only [neg_zero, sub_zero] using
        localQuotient_weighted p A D β 0 0 hA hD (by simpa using hD₀i) j
    · exact valAtLeast_zero _ _
  obtain ⟨W,hW⟩ := Padic.truncSeries_localQuotient_congruence A D hD₀ m
  change A-D*P = X^m*W at hW
  have hWi : PolyWeighted p W β 0 := by
    intro j
    have hm := (polyWeighted_mul hD hP) (j+m)
    simp only [zero_add, zero_mul, sub_zero] at hm
    have ha := hA (j+m)
    simp only [zero_mul, sub_zero] at ha
    have hs := valAtLeast_sub ha hm
    rw [← coeff_sub, hW, coeff_X_pow_mul] at hs
    simpa only [zero_mul, sub_zero] using hs
  have hrem := localQuotient_weighted p (taylor x W) (taylor x D) β 0 0
    (shift_keeps_constant_floor p W x β hWi hxi)
    (shift_keeps_constant_floor p D x 0 hD hxi) (by simpa using hDxi) 4
  have hPow : ((X+C x : ℚ[X])^m).coeff 0 ≠ 0 := by
    rw [coeff_X_add_C_pow]
    simpa using pow_ne_zero m hx
  have hshift : taylor x A =
      taylor x D * taylor x P + (X+C x)^m * taylor x W := by
    have he : A = D*P+X^m*W := by linear_combination hW
    rw [he, map_add, taylor_mul, taylor_mul, taylor_X_pow]
  have hsum :
      (∑ ℓ ∈ Icc 1 m, ((ℓ+3).choose 4 : ℚ) * localQuotient A D (m-ℓ) *
        (1/x^(ℓ+4))) =
      localQuotient (taylor x P) ((X+C x)^m) 4 := by
    dsimp only [P]
    rw [trunc_eq_principal_sum, Padic.principalPart_fourth_Hasse _ _ _ hx]
  refine ⟨-localQuotient (taylor x W) (taylor x D) 4, ?_, ?_⟩
  · simpa only [zero_mul, sub_zero] using valAtLeast_neg hrem
  · rw [hsum, hshift, mul_comm ((X+C x)^m) (taylor x D),
      Padic.coeff_quotient_product_add _ _ _ _ _ hDx hPow]
    ring

end OddZetaFour.G46.Arithmetic
