import OddZetaFour.G46.PolynomialModel
import OddZetaSix.B40a.Identity.Basis

/-! Congruence between the actual G46 factorial and monomial moment matrices. -/

noncomputable section
open Polynomial Finset OddZetaSix
open scoped BigOperators

namespace OddZetaFour.G46.Padic

theorem localQuotient_add (A B D : ℚ[X]) (r : ℕ) :
    localQuotient (A+B) D r = localQuotient A D r + localQuotient B D r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rw [localQuotient.eq_def (A+B) D r, localQuotient.eq_def A D r, localQuotient.eq_def B D r,coeff_add]
    simp_rw [show ∀ i : Fin r, localQuotient (A+B) D i.val =
      localQuotient A D i.val + localQuotient B D i.val from fun i => ih i.val i.isLt,
      mul_add,Finset.sum_add_distrib]
    ring

theorem localQuotient_C_mul (A D : ℚ[X]) (c : ℚ) (r : ℕ) :
    localQuotient (C c * A) D r = c * localQuotient A D r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rw [localQuotient.eq_def (C c*A) D r,localQuotient.eq_def A D r,coeff_C_mul]
    simp_rw [show ∀ i : Fin r, localQuotient (C c*A) D i.val =
      c * localQuotient A D i.val from fun i => ih i.val i.isLt]
    have hh : (∑ i : Fin r, D.coeff (r-i.val) * (c*localQuotient A D i.val)) =
        c * ∑ i : Fin r, D.coeff (r-i.val) * localQuotient A D i.val := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [hh]
    ring

def momentMap (n : ℕ) : ℚ[X] →ₗ[ℚ] FourPolynomial where
  toFun f := fourEntry n f 1
  map_add' f g := by
    unfold fourEntry localPrincipal
    simp only [mul_one,add_comp,mul_add,map_add,localQuotient_add,map_add,add_mul,
      Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    unfold fourEntry localPrincipal
    simp only [mul_one,mul_comp,C_comp]
    have move :
        C (normalization n) * numerator n * (C c * f.comp (X + C (center n : ℚ))) =
          C c * (C (normalization n) * numerator n * f.comp (X + C (center n : ℚ))) := by ring
    simp only [move, taylor_mul,taylor_C,localQuotient_C_mul, map_mul, Finset.mul_sum, mul_sub]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring

theorem momentMap_mul (n : ℕ) (f g : ℚ[X]) :
    momentMap n (f*g) = fourEntry n f g := by
  change fourEntry n (f*g) 1 = _
  simp only [fourEntry,localPrincipal,mul_one]

theorem evenBasis_expand (n : ℕ) (i : Fin (fourRank n)) :
    evenBasis i = ∑ j : Fin (fourRank n), (OddZetaSix.B40a.inSquareBasis i).coeff j • (X:ℚ[X])^(2*j.val) := by
  have hh := (OddZetaSix.B40a.inSquareBasis i).as_sum_range_C_mul_X_pow'
    (show (OddZetaSix.B40a.inSquareBasis i).natDegree < fourRank n by rw [OddZetaSix.B40a.inSquareBasis_degree]; exact i.isLt)
  have hc := congrArg (fun p : ℚ[X] => p.comp (X^2)) hh
  simpa only [OddZetaSix.B40a.inSquareBasis_comp,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,
    ← pow_mul,← Fin.sum_univ_eq_sum_range,Polynomial.smul_eq_C_mul] using hc

def changeMatrix (n : ℕ) : Matrix (Fin (fourRank n)) (Fin (fourRank n)) FourPolynomial :=
  fun i j => MvPolynomial.C ((OddZetaSix.B40a.inSquareBasis i).coeff j)

theorem Hpoly_congruence (n : ℕ) :
    Hpoly n = changeMatrix n * Hpow n * (changeMatrix n).transpose := by
  apply Matrix.ext
  intro i j
  simp only [Hpoly,Hpow,changeMatrix,Matrix.mul_apply,Matrix.transpose_apply]
  rw [← momentMap_mul, evenBasis_expand n i, evenBasis_expand n j,
    Finset.sum_mul, map_sum]
  simp only [Finset.mul_sum,map_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, momentMap_mul,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  ring

theorem changeMatrix_det (n : ℕ) :
    (changeMatrix n).det = MvPolynomial.C (∏ i : Fin (fourRank n), OddZetaSix.B40a.squareScaling i) := by
  have h : (changeMatrix n).IsLowerTriangular := by
    intro i j hij
    unfold changeMatrix
    rw [coeff_eq_zero_of_natDegree_lt, map_zero]
    rwa [OddZetaSix.B40a.inSquareBasis_degree]
  rw [Matrix.det_of_isLowerTriangular _ h, map_prod]
  apply prod_congr rfl
  intro i _
  rw [changeMatrix, OddZetaSix.B40a.inSquareBasis_diag_coeff]

/-- Basis change is invertible at every rational specialization, independently
of the prime used to prove nonvanishing in the monomial basis. -/
theorem Hpoly_eval_nonzero_of_Hpow (n : ℕ) (q : Fin 4 → ℚ)
    (h : ((Hpow n).map (MvPolynomial.eval q)).det ≠ 0) :
    ((Hpoly n).map (MvPolynomial.eval q)).det ≠ 0 := by
  change ((MvPolynomial.eval q).mapMatrix (Hpoly n)).det ≠ 0
  rw [← RingHom.map_det, Hpoly_congruence, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, changeMatrix_det, map_mul, map_mul, MvPolynomial.eval_C]
  have hn : (∏ i : Fin (fourRank n), OddZetaSix.B40a.squareScaling i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => OddZetaSix.B40a.squareScaling_ne_zero i
  have he : (MvPolynomial.eval q) (Hpow n).det ≠ 0 := by
    rw [RingHom.map_det]
    exact h
  exact mul_ne_zero (mul_ne_zero hn he) hn

end OddZetaFour.G46.Padic

