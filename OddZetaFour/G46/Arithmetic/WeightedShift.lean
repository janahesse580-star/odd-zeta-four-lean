import OddZetaFour.G46.Arithmetic.WeightedRemainder

/-! Valuation weights under an integral change of Taylor center. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem weighted_pow (p : ℕ) [Fact p.Prime] (A : ℚ[X]) (v slope : ℤ)
    (hA : PolyWeighted p A v slope) (m : ℕ) :
    PolyWeighted p (A^m) ((m : ℤ)*v) slope := by
  induction m with
  | zero => simpa using polyWeighted_one p slope
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact polyWeighted_mul ih hA

private theorem polyWeighted_taylor_of_linear (p : ℕ) [Fact p.Prime] (F : ℚ[X]) (x : ℚ)
    (floor slope : ℤ) (hF : PolyWeighted p F floor slope)
    (hX : PolyWeighted p (X+C x) slope slope) :
    PolyWeighted p (taylor x F) floor slope := by
  have he : taylor x F = ∑ j ∈ range (F.natDegree+1), C (F.coeff j)*(X+C x)^j := by
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self F.natDegree)]
    simp only [map_sum, taylor_mul, taylor_C, taylor_X_pow]
  rw [he]
  apply polyWeighted_sum
  intro j _
  have hw := polyWeighted_mul (polyWeighted_C (hF j)) (weighted_pow p _ slope slope hX j)
  convert hw using 1
  ring

theorem polyWeighted_taylor_int (p : ℕ) [Fact p.Prime] (F : ℚ[X]) (x floor : ℤ)
    (hF : PolyWeighted p F floor 0) : PolyWeighted p (taylor (x : ℚ) F) floor 0 :=
  polyWeighted_taylor_of_linear p F _ floor 0 hF (polyWeighted_linear_int_slope x 0 le_rfl)

theorem valAtLeast_taylor_shift_min (p k : ℕ) [Fact p.Prime] (F : ℚ[X]) (x : ℤ)
    (hx : (p : ℤ) ∣ x)
    (hF : ∀ j : ℕ, ValAtLeast p (-min (j : ℤ) (k : ℤ)) (F.coeff j)) (a : ℕ) :
    ValAtLeast p (-min (a : ℤ) (k : ℤ)) ((taylor (x : ℚ) F).coeff a) := by
  have h0 : PolyWeighted p F (-(k : ℤ)) 0 := by
    intro j
    simpa only [zero_mul, sub_zero] using
      valAtLeast_mono (hF j) (neg_le_neg (min_le_right _ _))
  have h1 : PolyWeighted p F 0 1 := by
    intro j
    simpa only [one_mul, zero_sub] using
      valAtLeast_mono (hF j) (neg_le_neg (min_le_left _ _))
  have hu : PolyWeighted p (X+C (x : ℚ)) 1 1 := by
    simpa only [hx, ite_true] using polyWeighted_linear_int (p := p) x
  by_cases ha : (a : ℤ) ≤ k
  · rw [min_eq_left ha]
    simpa only [one_mul, zero_sub] using polyWeighted_taylor_of_linear p F _ 0 1 h1 hu a
  · rw [min_eq_right (le_of_not_ge ha)]
    simpa only [zero_mul, sub_zero] using polyWeighted_taylor_int p F x _ h0 a

end OddZetaFour.G46.Arithmetic

