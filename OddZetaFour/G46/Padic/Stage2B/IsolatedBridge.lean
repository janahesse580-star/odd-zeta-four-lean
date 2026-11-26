import OddZetaFour.G46.Padic.Stage2B.IsolatedHasse
import OddZetaFour.G46.Padic.Stage2B.PairResidues

/-! The singular harmonic term and the full kernel at the isolated site. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

private theorem localQuotient_integral {S : Subring ℚ} (A D : ℚ[X])
    (hA : PolyInSubring S A) (hD : PolyInSubring S D) (hU : (D.coeff 0)⁻¹ ∈ S)
    (j : ℕ) : localQuotient A D j ∈ S := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [localQuotient.eq_def,div_eq_mul_inv]
    refine S.mul_mem (S.sub_mem (hA j) (S.sum_mem ?_)) hU
    intro i _
    exact S.mul_mem (hD _) (ih i.val i.isLt)

private theorem int_difference_inverse_integral (p : ℕ) [Fact p.Prime] (z : ℤ)
    (h : ¬ (p : ℤ) ∣ z) : ((z : ℚ)⁻¹) ∈ sixGateIntegralRing p := by
  apply sixGateIntegralRing_inv_of_unit
  · intro hz
    exact h (by rw [(show z = 0 by exact_mod_cast hz)]; exact dvd_zero _)
  · rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h]
    rfl

theorem isolated_cofactor_inv_at_minus_prime (n k : ℕ) [Fact (windowPrime n).Prime]
    (hk : k ∈ kernelPoleSet n)
    (hsep : ∀ a ∈ (kernelPoleSet n).erase k, ¬ (windowPrime n : ℤ) ∣ (a : ℤ)-k) :
    ((taylor (-(windowPrime n : ℚ)) (taylor (-(k : ℚ)) (regularDenominator n k))).coeff 0)⁻¹
      ∈ sixGateIntegralRing (windowPrime n) := by
  let p := windowPrime n
  let S := sixGateIntegralRing p
  rw [taylor_taylor, taylor_coeff_zero, regularDenominator_eq_erase n k hk,
    eval_prod, ← Finset.prod_inv_distrib]
  apply S.prod_mem
  intro a ha
  simp only [eval_pow,eval_add,eval_X,eval_C,← inv_pow]
  have hz : ¬ (p : ℤ) ∣ (a : ℤ)-k-p := by
    intro h
    have h' := dvd_add h (dvd_refl (p : ℤ))
    rw [sub_add_cancel] at h'
    exact hsep a ha h'
  apply S.pow_mem
  have hshift : -(p : ℚ)+(-(k : ℚ))+(a : ℚ) = (((a : ℤ)-k-p : ℤ) : ℚ) := by
    push_cast
    ring
  change ((-(p : ℚ)+(-(k : ℚ))+(a : ℚ))⁻¹) ∈ S
  rw [hshift]
  exact int_difference_inverse_integral p _ hz

theorem local_cofactor_const_shift_not_zero (n k : ℕ) (hk : k ∈ kernelPoleSet n)
    (x : ℚ) (hne : ∀ a ∈ (kernelPoleSet n).erase k, (a : ℚ)+x-k ≠ 0) :
    (taylor x (taylor (-(k : ℚ)) (regularDenominator n k))).coeff 0 ≠ 0 := by
  rw [taylor_taylor, taylor_coeff_zero, regularDenominator_eq_erase n k hk, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  simp only [eval_pow,eval_add,eval_X,eval_C]
  apply pow_ne_zero
  convert hne a ha using 1
  ring

private theorem truncSeries_eq_principal_sum (m : ℕ) (u : ℕ → ℚ) :
    truncSeries m u = ∑ l ∈ Icc 1 m, C (u (m-l))*X^(m-l) := by
  unfold truncSeries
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

theorem isolated_normalized_factor_unit (n : ℕ) [hp : Fact (windowPrime n).Prime] :
    normalization n / (windowPrime n : ℚ)^6 ≠ 0 ∧
      padicValRat (windowPrime n) (normalization n / (windowPrime n : ℚ)^6) = 0 := by
  have hN := kernelNormalization_ne_zero n
  have hP : (windowPrime n : ℚ)^6 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  refine ⟨div_ne_zero hN hP, ?_⟩
  rw [padicValRat.div hN hP, normalization_val hp.out, padicValRat.pow,
    padicValRat.self hp.out.one_lt]
  norm_num

/-- At the reflected singular displacement −p, the singular harmonic
contribution is the fourth Hasse coefficient of the normalized full kernel
times p^6, up to a p^6-integral term. -/
theorem isolated_singular_as_Hasse (n r : ℕ) [hp : Fact (windowPrime n).Prime]
    (hhi : r ≤ 16*n)
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g)
    (hfEven : f.comp (-X) = f) (hgEven : g.comp (-X) = g) :
    let p := windowPrime n
    let k := center n-r
    let x := -(p : ℚ)
    let A := C (normalization n / (p : ℚ)^6)*numerator n*(f*g).comp (X+C (center n : ℚ))
    let D := regularDenominator n k
    ∃ e : ℚ, e ∈ sixGateIntegralRing p ∧
      isolatedSingularMoment p n (center n+r) f g =
        (p : ℚ)^6 * localQuotient (taylor (x-(k : ℚ)) A)
          (((X+C x)^10)*taylor (x-(k : ℚ)) D) 4 + (p : ℚ)^6*e := by
  dsimp only []
  let p := windowPrime n
  let S := sixGateIntegralRing p
  let k := center n-r
  let x := -(p : ℚ)
  let κ := normalization n / (p : ℚ)^6
  let A₀ := C κ*numerator n*(f*g).comp (X+C (center n : ℚ))
  let D₀ := regularDenominator n k
  let A := taylor (-(k : ℚ)) A₀
  let D := taylor (-(k : ℚ)) D₀
  let P := truncSeries 10 (localQuotient A D)
  obtain ⟨hk,_⟩ := isolated_window_poles_mem hhi
  obtain ⟨hsep,_⟩ := isolated_window_poles_separated hhi
  obtain ⟨hord₁,hord₂⟩ := isolated_window_pole_order hhi
  have hx : x ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hp.out.ne_zero)
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hκ : κ ∈ S := (sixGateIntegralRing_mem_iff p κ).mpr (isolated_normalized_factor_unit n).2.ge
  have hA₀ : PolyInSubring S A₀ :=
    polyInSubring_mul (polyInSubring_mul (polyInSubring_C hκ) (numerator_integral n S))
      (polyInSubring_comp (polyInSubring_mul hf hg)
        (polyInSubring_add polyInSubring_X (polyInSubring_C (natCast_mem _ _))))
  have hA : PolyInSubring S A := polyInSubring_taylor hA₀ (S.neg_mem (natCast_mem _ _))
  have hD : PolyInSubring S D := regularCofactor_integral n p k hk
  have hDinv : (D.coeff 0)⁻¹ ∈ S := regularCofactor_inv_mem n p k hk hsep
  have hD0 : D.coeff 0 ≠ 0 := by
    simp only [D,D₀,regularDenominator_eq_erase n k hk]
    exact kernelLocalCofactor_ne_zero_coeff n k
  have hDx := isolated_cofactor_inv_at_minus_prime n k hk hsep
  have hDx₀ : (taylor x D).coeff 0 ≠ 0 := by
    apply local_cofactor_const_shift_not_zero n k hk x
    intro a ha he
    have hEq : (a : ℤ)-k = (p : ℤ) := by
      apply Rat.intCast_injective
      push_cast
      dsimp [x] at he
      linarith
    exact hsep a ha (hEq.symm ▸ dvd_refl _)
  have hP : PolyInSubring S P := by
    intro d
    change (truncSeries 10 (localQuotient A D)).coeff d ∈ S
    rw [truncSeries_coeff]
    split_ifs
    · exact localQuotient_integral A D hA hD hDinv d
    · exact S.zero_mem
  obtain ⟨W,hW⟩ := truncSeries_localQuotient_congruence A D hD0 10
  have hWi : PolyInSubring S W := by
    intro d
    have hh := (polyInSubring_sub hA (polyInSubring_mul hD hP)) (d+10)
    rw [hW,coeff_X_pow_mul] at hh
    exact hh
  have hshift : taylor x A =
      taylor x D * taylor x P + (X+C x)^10 * taylor x W := by
    have hh : A = D*P+X^10*W := by linear_combination hW
    rw [hh,map_add,taylor_mul,taylor_mul,taylor_X_pow]
  have hN : normalization n = (p : ℚ)^6*κ := by dsimp [κ]; field_simp
  have hPactual (ℓ : ℕ) :
      localPrincipal n k ℓ f g = (p : ℚ)^6 * localQuotient A D (10-ℓ) := by
    have hnum : C (normalization n) * numerator n * (f*g).comp (X+C (center n : ℚ)) =
        C ((p : ℚ)^6)*A₀ := by rw [hN, C_mul]; simp only [A₀,mul_assoc]
    unfold localPrincipal
    rw [hord₁,hnum,taylor_mul,taylor_C,localQuotient_C_mul]
  have hreflect : kernelReflectedPole n k = center n+r := by
    unfold k kernelReflectedPole center
    omega
  have hPpair (ℓ : ℕ) (hℓ : ℓ ∈ Icc 1 10) :
      localPrincipal n (center n+r) ℓ f g =
        reflectedSign ℓ * localPrincipal n k ℓ f g := by
    rw [← hreflect]
    exact localPrincipal_reflected n k ℓ f g hfEven hgEven hk
      (by rw [hord₁]; exact (mem_Icc.mp hℓ).2)
  have hsign (ℓ : ℕ) :
      -(reflectedSign ℓ) * (1/(p : ℚ)^(ℓ+4)) = 1/x^(ℓ+4) := by
    have hs : -(reflectedSign ℓ) = (-1 : ℚ)^(ℓ+4) := by norm_num [reflectedSign,pow_add]
    rw [hs]
    apply (eq_div_iff (pow_ne_zero _ hx)).mpr
    have hspec : x^(ℓ+4) = (-1 : ℚ)^(ℓ+4)*(p : ℚ)^(ℓ+4) := by
      dsimp [x]
      rw [← mul_pow,neg_one_mul]
    rw [hspec]
    have hsq : (-1 : ℚ)^(ℓ+4)*(-1 : ℚ)^(ℓ+4)=1 := by rw [← mul_pow]; norm_num
    calc
      _ = ((-1 : ℚ)^(ℓ+4)*(-1 : ℚ)^(ℓ+4)) *
          ((1/(p : ℚ)^(ℓ+4))*(p : ℚ)^(ℓ+4)) := by ring
      _ = 1 := by rw [hsq,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hsing :
      isolatedSingularMoment p n (center n+r) f g =
        (p : ℚ)^6 * localQuotient (taylor x P) ((X+C x)^10) 4 := by
    dsimp only [P]
    rw [isolatedSingularMoment,hord₂,truncSeries_eq_principal_sum,
      principalPart_fourth_Hasse _ _ _ hx,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    rw [hPpair ℓ hℓ,hPactual ℓ,← hsign]
    ring
  have hPow : ((X+C x : ℚ[X])^10).coeff 0 ≠ 0 := by
    rw [coeff_X_add_C_pow]
    simpa using pow_ne_zero 10 hx
  have hxI : x ∈ S := S.neg_mem (natCast_mem S p)
  have hrem : localQuotient (taylor x W) (taylor x D) 4 ∈ S :=
    localQuotient_integral (taylor x W) (taylor x D) (polyInSubring_taylor hWi hxI)
      (polyInSubring_taylor hD hxI) hDx 4
  refine ⟨-localQuotient (taylor x W) (taylor x D) 4, S.neg_mem hrem, ?_⟩
  rw [← show taylor x A = taylor (x-(k : ℚ)) A₀ by simp [A,taylor_taylor, sub_eq_add_neg],
    ← show taylor x D = taylor (x-(k : ℚ)) D₀ by simp [D,taylor_taylor, sub_eq_add_neg], hshift,
    mul_comm ((X+C x)^10) (taylor x D),
    coeff_quotient_product_add _ _ _ _ _ hDx₀ hPow, hsing]
  ring

end OddZetaFour.G46.Padic
