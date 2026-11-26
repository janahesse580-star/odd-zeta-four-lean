import OddZetaFour.G46.Padic.Stage2B.Isolated
import OddZetaFour.G46.Padic.IsolatedBlock

/-! Finite coefficient bridges for the isolated tenfold pole. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem localQuotient_scale (A D : ℚ[X]) (u : ℚ) (j : ℕ) :
    localQuotient (A.comp (C u*X)) (D.comp (C u*X)) j =
      localQuotient A D j * u^j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [localQuotient.eq_def (A.comp (C u*X)), localQuotient.eq_def A]
    simp only [comp_C_mul_X_coeff, pow_zero, mul_one]
    have hs : (∑ i : Fin j, D.coeff (j-i.val) * u^(j-i.val) *
          localQuotient (A.comp (C u*X)) (D.comp (C u*X)) i.val) =
        (∑ i : Fin j, D.coeff (j-i.val) * localQuotient A D i.val) * u^j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.val i.isLt]
      calc
        _ = (D.coeff (j-i.val) * localQuotient A D i.val) * (u^(j-i.val)*u^i.val) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
    rw [hs, ← sub_mul]
    ring

theorem coeff_quotient_product_add (A B D E : ℚ[X]) (k : ℕ)
    (hD : D.coeff 0 ≠ 0) (hE : E.coeff 0 ≠ 0) :
    localQuotient (D*A + E*B) (D*E) k =
      localQuotient A E k + localQuotient B D k := by
  let U := truncatedQuotient A E (k+1)
  let V := truncatedQuotient B D (k+1)
  have hU : X^(k+1) ∣ A - E*U := truncatedQuotient_dvd A E hE (k+1)
  have hV : X^(k+1) ∣ B - D*V := truncatedQuotient_dvd B D hD (k+1)
  have hmod : X^(k+1) ∣ D*A + E*B - (D*E)*(U+V) := by
    rw [show D*A + E*B - (D*E)*(U+V) = D*(A-E*U) + E*(B-D*V) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  have hn : (D*E).coeff 0 ≠ 0 := by rw [mul_coeff_zero]; exact mul_ne_zero hD hE
  have hk : k < k+1 := Nat.lt_succ_self _
  rw [localQuotient_eq_coeff_of_congruence _ _ _ hn _ hmod _ hk, coeff_add,
    localQuotient_eq_coeff_of_congruence A E U hE _ hU _ hk,
    localQuotient_eq_coeff_of_congruence B D V hD _ hV _ hk]

theorem coeff_triple_mul_within {d : ℕ} (hd : 0 < d) (A F G : ℚ[X]) :
    (F*(G*A)).coeff (d-1) =
      ∑ i ∈ range d, ∑ j ∈ range d,
        if i+j < d then F.coeff i * (G.coeff j * A.coeff (d-1-i-j)) else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i z => F.coeff i * (G*A).coeff z), show (d-1).succ = d by omega]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => G.coeff j * A.coeff k),
    mul_sum]
  have hsub : range (d-1-i).succ ⊆ range d := range_mono (by omega)
  calc
    _ = ∑ j ∈ range (d-1-i).succ,
      if i+j < d then F.coeff i * (G.coeff j * A.coeff (d-1-i-j)) else 0 := by
        apply sum_congr rfl
        intro j hj
        rw [ite_eq_left (by have := mem_range.mp hj; omega)]
    _ = _ := sum_subset hsub fun j _ hj => by
      rw [ite_eq_right (by simp only [mem_range] at hj; omega)]

/-- The coefficient at the actual evaluation point is the stated isolated
head acting on the jets at that point. Its truncation discards every term
with total jet order at least d. -/
theorem isolatedHead_jet_coefficient (p d : ℕ) (A F G : ℚ[X])
    (hp : (p : ℚ) ≠ 0) (hd : 0 < d) :
    (∑ i : Fin d, ∑ j : Fin d, F.coeff i.val * isolatedHead p d A.coeff i j * G.coeff j.val) =
      (p : ℚ)^(-3-(d : ℤ)) *
        ((F.comp (C (p : ℚ)*X))*((G.comp (C (p : ℚ)*X))*A)).coeff (d-1) := by
  rw [coeff_triple_mul_within hd, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [isolatedHead_apply p d A.coeff i j hp]
  by_cases hij : i.val+j.val < d
  · rw [ite_eq_left hij, ite_eq_left hij, comp_C_mul_X_coeff, comp_C_mul_X_coeff,
      zpow_add₀ hp, zpow_add₀ hp, zpow_natCast, zpow_natCast]
    ring
  · simp [hij]

end OddZetaFour.G46.Padic
