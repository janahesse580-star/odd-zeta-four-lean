import OddZetaFour.G46.Padic.Stage2B.IsolatedJets
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc

/-! Finite fourth Hasse coefficients of shifted principal parts. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

private def reciprocalLinearPower (x : ℚ) (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.C ((x^m)⁻¹) *
    PowerSeries.rescale x⁻¹ (PowerSeries.binomialSeries ℚ (-(m : ℚ)))

private theorem reciprocalLinearPower_mul (x : ℚ) (m : ℕ) (hx : x ≠ 0) :
    ((((X+C x)^m : ℚ[X]) : PowerSeries ℚ)) * reciprocalLinearPower x m = 1 := by
  have hc : PowerSeries.C x * PowerSeries.C (x⁻¹) = (1 : PowerSeries ℚ) := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have hlin : ((X+C x : ℚ[X]) : PowerSeries ℚ) =
      PowerSeries.C x * (1+PowerSeries.C x⁻¹*PowerSeries.X) := by
    rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C,mul_add,mul_one,
      ← mul_assoc,hc,one_mul,add_comm]
  have hplus :
      PowerSeries.rescale x⁻¹ (PowerSeries.binomialSeries ℚ (m : ℚ)) =
        (1+PowerSeries.C x⁻¹*PowerSeries.X)^m := by
    rw [PowerSeries.binomialSeries_nat, map_pow, map_add, map_one, PowerSeries.rescale_X]
  have hcancel : PowerSeries.C x^m * PowerSeries.C ((x^m)⁻¹) = (1 : PowerSeries ℚ) := by
    rw [← map_pow, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hx), map_one]
  rw [Polynomial.coe_pow, hlin, mul_pow, ← hplus, reciprocalLinearPower]
  calc
    _ = (PowerSeries.C x^m * PowerSeries.C ((x^m)⁻¹)) *
      PowerSeries.rescale x⁻¹
        ((PowerSeries.binomialSeries ℚ (m : ℚ)) * PowerSeries.binomialSeries ℚ (-(m : ℚ))) := by
          rw [map_mul]
          ring
    _ = 1 := by
      rw [hcancel, one_mul, ← PowerSeries.binomialSeries_add, add_neg_cancel,
        PowerSeries.binomialSeries_zero, map_one]

private theorem reciprocalLinearPower_four (x : ℚ) (m : ℕ) (hm : 0 < m) :
    PowerSeries.coeff 4 (reciprocalLinearPower x m) = ((m+3).choose 4 : ℚ) / x^(m+4) := by
  rw [reciprocalLinearPower, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.binomialSeries_coeff, Ring.choose_neg]
  have hsign : Int.negOnePow ((4 : ℕ) : ℤ) = 1 := Int.negOnePow_even _ ⟨2,by norm_num⟩
  rw [hsign, one_smul]
  have hidx : (m : ℚ) + (4 : ℕ) - 1 = ((m+3 : ℕ) : ℚ) := by push_cast; ring
  rw [hidx, Ring.choose_natCast]
  simp only [smul_eq_mul,mul_one, inv_pow, pow_add, mul_inv_rev, div_eq_mul_inv]
  ring

private theorem localQuotient_eq_series_coeff (A D : ℚ[X]) (Q : PowerSeries ℚ) (j : ℕ)
    (hD : D.coeff 0 ≠ 0) (hAQ : (D : PowerSeries ℚ)*Q = A) :
    localQuotient A D j = PowerSeries.coeff j Q := by
  let P := PowerSeries.trunc (j+1) Q
  have hmod : X^(j+1) ∣ A - D*P := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    have h := congrArg (fun W : PowerSeries ℚ => (PowerSeries.trunc (j+1) W).coeff i) hAQ
    have ht : PowerSeries.trunc (j+1) (((D*P : ℚ[X]) : PowerSeries ℚ)) =
        PowerSeries.trunc (j+1) ((D : PowerSeries ℚ)*Q) := by
      rw [Polynomial.coe_mul]
      exact PowerSeries.trunc_mul_trunc _ _
    rw [← ht, PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,
      ite_eq_left hi,ite_eq_left hi,Polynomial.coeff_coe,Polynomial.coeff_coe] at h
    rw [coeff_sub, h, sub_self]
  rw [localQuotient_eq_coeff_of_congruence A D P hD _ hmod _ (Nat.lt_succ_self _)]
  change (PowerSeries.trunc (j+1) Q).coeff j = _
  rw [PowerSeries.coeff_trunc,ite_eq_left (Nat.lt_succ_self _)]

/-- Finite evaluation of the normalized fourth derivative of a principal
part at a nonzero displacement. The series multiplication is used only
through its degree-four coefficient. -/
theorem principalPart_fourth_Hasse (m : ℕ) (a : ℕ → ℚ) (x : ℚ) (hx : x ≠ 0) :
    localQuotient (taylor x (∑ ℓ ∈ Icc 1 m, C (a ℓ)*X^(m-ℓ))) ((X+C x)^m) 4 =
      ∑ ℓ ∈ Icc 1 m, ((ℓ+3).choose 4 : ℚ)*a ℓ*(1/x^(ℓ+4)) := by
  let Q : PowerSeries ℚ := ∑ ℓ ∈ Icc 1 m, PowerSeries.C (a ℓ)*reciprocalLinearPower x ℓ
  have hQ :
      (((X+C x)^m : ℚ[X]) : PowerSeries ℚ)*Q =
        (taylor x (∑ ℓ ∈ Icc 1 m, C (a ℓ)*X^(m-ℓ)) : ℚ[X]) := by
    dsimp only [Q]
    rw [Finset.mul_sum,map_sum]
    change _ = (Polynomial.coeToPowerSeries.ringHom :
      ℚ[X] →+* PowerSeries ℚ) (∑ ℓ ∈ Icc 1 m, taylor x (C (a ℓ)*X^(m-ℓ)))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hm := (mem_Icc.mp hℓ).2
    simp only [Polynomial.coeToPowerSeries.ringHom_apply,taylor_mul,taylor_C,taylor_pow,taylor_X,
      Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow]
    let L : PowerSeries ℚ := (X+C x : ℚ[X])
    have hl : L^m = L^(m-ℓ)*L^ℓ := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    change L^m * (PowerSeries.C (a ℓ)*reciprocalLinearPower x ℓ) =
      PowerSeries.C (a ℓ)*L^(m-ℓ)
    rw [hl]
    calc
      _ = (PowerSeries.C (a ℓ)*L^(m-ℓ)) *
          ((((X+C x)^ℓ : ℚ[X]) : PowerSeries ℚ) * reciprocalLinearPower x ℓ) := by
            rw [Polynomial.coe_pow]
            change _ = (PowerSeries.C (a ℓ)*L^(m-ℓ))*(L^ℓ*reciprocalLinearPower x ℓ)
            ring
      _ = _ := by rw [reciprocalLinearPower_mul x ℓ hx,mul_one]
  have hD : ((X+C x : ℚ[X])^m).coeff 0 ≠ 0 := by
    rw [coeff_X_add_C_pow]
    simpa using pow_ne_zero m hx
  rw [localQuotient_eq_series_coeff _ _ Q 4 hD hQ]
  unfold Q
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  rw [PowerSeries.coeff_C_mul,reciprocalLinearPower_four x ℓ (by have := (mem_Icc.mp hℓ).1; omega)]
  ring

end OddZetaFour.G46.Padic
