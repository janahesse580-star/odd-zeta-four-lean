import OddZetaFour.G46.Padic.ReflectedMoments

/-! Reflection of the frozen Taylor recurrence for arbitrary even test
polynomials, and its specialization to genuine power-basis moments. -/

noncomputable section

namespace OddZetaFour.G46.Padic

open Polynomial Finset

private theorem poleOrder_reflection (n k : ℕ) :
    poleOrder n (kernelReflectedPole n k) = poleOrder n k := by
  simpa only [kernelPoleOrder_eq_poleOrder] using kernel_pole_order_reflection n k

private theorem coeff_comp_neg (P : ℚ[X]) (j : ℕ) :
    (P.comp (-X)).coeff j = (-1 : ℚ)^j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [add_comp, coeff_add, hP, hQ, mul_add]
  | monomial d a =>
    rw [monomial_comp, neg_pow, show (-1 : ℚ[X]) = C (-1 : ℚ) by simp,
      ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs <;> simp_all [mul_comm]

private theorem taylor_reflection (n k : ℕ) (hk : k ∈ kernelPoleSet n) (P : ℚ[X]) :
    taylor (-(k : ℚ)) (P.comp (-X - C (82*(n : ℚ)+2))) =
      (taylor (-(kernelReflectedPole n k : ℚ)) P).comp (-X) := by
  have hb := (kernel_pole_address_bounds n k hk).2
  have hr : (kernelReflectedPole n k : ℚ) = 82*(n : ℚ)+2-k := by
    rw [kernelReflectedPole, Nat.cast_sub (by omega : k ≤ 82*n+2)]
    push_cast
    ring
  simp only [taylor_apply, comp_assoc, sub_comp, neg_comp, X_comp, C_comp, add_comp]
  rw [hr]
  simp only [map_neg, map_sub, map_add, map_mul, map_ofNat]
  congr 1
  ring

private theorem regularDenominator_reflection (n k : ℕ) (hk : k ∈ kernelPoleSet n) :
    (regularDenominator n k).comp (-X - C (82*(n : ℚ)+2)) =
      C ((-1 : ℚ)^(kernelPoleOrder n k)) * regularDenominator n (kernelReflectedPole n k) := by
  let m := kernelPoleOrder n k
  have hm : 0 < m := kernel_pole_order_positive n k hk
  have hl : m-1 < m := by omega
  have hm1 : m-1+1 = m := by omega
  have hkr := (kernel_pole_mem_reflection n k).mpr hk
  have hleft : kernelPoleComplement n k (m-1) = regularDenominator n k := by
    rw [kernelPoleComplement, hm1]
    change (X + C (k : ℚ)) ^ (m-m) * _ = _
    rw [Nat.sub_self, pow_zero, one_mul, regularDenominator_eq_erase n k hk]
  have hright : kernelPoleComplement n (kernelReflectedPole n k) (m-1) =
      regularDenominator n (kernelReflectedPole n k) := by
    rw [kernelPoleComplement, hm1, kernel_pole_order_reflection]
    change (X + C (kernelReflectedPole n k : ℚ)) ^ (m-m) * _ = _
    rw [Nat.sub_self, pow_zero, one_mul, regularDenominator_eq_erase n _ hkr]
  have h := kernelPoleComplement_reflection n k (m-1) hk hl
  rw [hleft, hright, hm1] at h
  simpa only [map_pow, map_neg, map_one] using h

private def testNumerator (n : ℕ) (f g : ℚ[X]) : ℚ[X] :=
  C (normalization n) * numerator n * (f*g).comp (X + C (center n : ℚ))

private theorem testNumerator_reflection (n : ℕ) (f g : ℚ[X])
    (hf : f.comp (-X) = f) (hg : g.comp (-X) = g) :
    (testNumerator n f g).comp (-X - C (82*(n : ℚ)+2)) = -testNumerator n f g := by
  have hc : 82*(n : ℚ)+2 = 2*(center n : ℚ) := by
    unfold center
    push_cast
    ring
  have hlin : (X + C (center n : ℚ)).comp (-X - C (82*(n : ℚ)+2)) =
      (-X).comp (X + C (center n : ℚ)) := by
    rw [hc]
    simp only [add_comp, X_comp, C_comp, neg_comp, map_mul, map_ofNat]
    ring
  have hmul :
      ((f*g).comp (X + C (center n : ℚ))).comp (-X - C (82*(n : ℚ)+2)) =
        (f*g).comp (X + C (center n : ℚ)) := by
    rw [comp_assoc, hlin, ← comp_assoc, mul_comp, hf, hg]
  unfold testNumerator
  rw [mul_comp, hmul, mul_comp, C_comp, kernelNumerator_reflection, mul_neg, neg_mul]

private theorem localQuotient_signed (A D B E : ℚ[X]) (s e : ℚ)
    (he : e*e = 1)
    (hA : ∀ j, A.coeff j = s * (-1)^j * B.coeff j)
    (hD : ∀ j, D.coeff j = e * (-1)^j * E.coeff j)
    (r : ℕ) :
    localQuotient A D r = s*e*(-1)^r * localQuotient B E r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hsum : (∑ i : Fin r, D.coeff (r-i.val) * localQuotient A D i.val) =
        (s * (-1)^r) * ∑ i : Fin r, E.coeff (r-i.val)*localQuotient B E i.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hD, ih i.val i.isLt]
      have hp : (-1 : ℚ)^(r-i.val)*(-1)^i.val = (-1)^r := by
        rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
      calc
        _ = (s*(e*e)*((-1)^(r-i.val)*(-1)^i.val)) *
            (E.coeff (r-i.val) * localQuotient B E i.val) := by ring
        _ = _ := by rw [hp, he, mul_one]
    conv_lhs => rw [localQuotient]
    conv_rhs => rw [localQuotient]
    rw [hsum, hA, hD, pow_zero, mul_one, ← mul_sub, mul_div_assoc]
    have hd (q : ℚ) : q / (e*E.coeff 0) = e*(q/E.coeff 0) := by
      by_cases h : E.coeff 0 = 0
      · simp [h]
      · have hn : e ≠ 0 := by
          intro hz
          simp [hz] at he
        apply (div_eq_iff (mul_ne_zero hn h)).2
        calc
          _ = (e*e)*((q/E.coeff 0)*E.coeff 0) := by rw [he, one_mul, div_mul_cancel₀ _ h]
          _ = _ := by ring
    rw [hd]
    ring

private theorem neg_one_sq_pow (m : ℕ) : (-1 : ℚ)^m * (-1)^m = 1 := by
  rw [← mul_pow]
  simp

/-- Local principal coefficients for even polynomial test factors carry exactly
the same reflection sign as the genuine partial fraction coefficients. -/
theorem localPrincipal_reflected (n k ℓ : ℕ) (f g : ℚ[X])
    (hf : f.comp (-X) = f) (hg : g.comp (-X) = g)
    (hk : k ∈ kernelPoleSet n) (hℓ : ℓ ≤ poleOrder n k) :
    localPrincipal n (kernelReflectedPole n k) ℓ f g =
      reflectedSign ℓ * localPrincipal n k ℓ f g := by
  let a := kernelReflectedPole n k
  let m := kernelPoleOrder n k
  let A := taylor (-(k : ℚ)) (testNumerator n f g)
  let B := taylor (-(a : ℚ)) (testNumerator n f g)
  let D := taylor (-(k : ℚ)) (regularDenominator n k)
  let E := taylor (-(a : ℚ)) (regularDenominator n a)
  let r := m-ℓ
  have hrA : -A = B.comp (-X) := by
    have h := taylor_reflection n k hk (testNumerator n f g)
    rwa [testNumerator_reflection n f g hf hg, map_neg] at h
  have hrD : C ((-1 : ℚ)^m)*D = E.comp (-X) := by
    have ha : a ∈ kernelPoleSet n := (kernel_pole_mem_reflection n k).mpr hk
    have h := taylor_reflection n k hk (regularDenominator n a)
    rw [regularDenominator_reflection n a ha] at h
    dsimp only [a] at h
    rwa [kernel_pole_reflection_involutive n k hk, kernel_pole_order_reflection, taylor_mul,
      taylor_C] at h
  have hA (j : ℕ) : A.coeff j = (-1 : ℚ) * (-1)^j * B.coeff j := by
    have h := congrArg (fun P : ℚ[X] => P.coeff j) hrA
    simp only [coeff_neg, coeff_comp_neg] at h
    linear_combination -h
  have hD (j : ℕ) : D.coeff j = (-1 : ℚ)^m * (-1)^j * E.coeff j := by
    have h := congrArg (fun P : ℚ[X] => P.coeff j) hrD
    simp only [coeff_C_mul, coeff_comp_neg] at h
    calc
      _ = ((-1 : ℚ)^m * (-1)^m)*D.coeff j := by rw [neg_one_sq_pow, one_mul]
      _ = _ := by rw [mul_assoc, h, ← mul_assoc]
  have he := localQuotient_signed A D B E (-1) ((-1)^m) (neg_one_sq_pow m) hA hD r
  have hm : ℓ ≤ m := by simpa only [m, kernelPoleOrder_eq_poleOrder] using hℓ
  have hs : (-1 : ℚ)*(-1)^m*(-1)^r = reflectedSign ℓ := by
    calc
      _ = (-1 : ℚ)^(m+r+1) := by rw [pow_succ, pow_add]; ring
      _ = _ := by
        rw [show m+r+1 = (ℓ+1)+2*r by dsimp [r]; omega, pow_add, pow_mul, reflectedSign]
        norm_num
  rw [hs] at he
  have hm' : poleOrder n a = m := by
    dsimp [a, m]
    rw [poleOrder_reflection, kernelPoleOrder_eq_poleOrder]
  have hm'' : poleOrder n k = m := (kernelPoleOrder_eq_poleOrder n k).symm
  unfold localPrincipal
  rw [hm', hm'']
  change localQuotient B E r = reflectedSign ℓ * localQuotient A D r
  rw [he, ← mul_assoc, reflectedSign, neg_one_sq_pow, one_mul]

theorem Hpow_reflected_pair (n : ℕ) (i j : Fin (fourRank n)) :
    Hpow n i j =
      MvPolynomial.C (1/2 : ℚ) * ∑ k ∈ kernelPoleSet n, ∑ ℓ ∈ Icc 1 (poleOrder n k),
        MvPolynomial.C ((ℓ+3).choose 4 * localPrincipal n k ℓ (X^(2*i.val)) (X^(2*j.val))) *
          ((1 + MvPolynomial.C (reflectedSign ℓ)) * zetaSymbol ℓ -
            MvPolynomial.C
              (lowerHarmonic (ℓ+4) (k-10*n-1) +
                reflectedSign ℓ * lowerHarmonic (ℓ+4) (kernelReflectedPole n k-10*n-1))) := by
  rw [Hpow_reflected_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  have hmono (d : ℕ) : ((X : ℚ[X])^(2*d)).comp (-X) = X^(2*d) := by
    rw [pow_comp, X_comp]
    exact (show Even (2*d) from ⟨d, by omega⟩).neg_pow X
  simp only [poleMomentTerm]
  rw [localPrincipal_reflected n k ℓ _ _ (hmono i.val) (hmono j.val) hk (mem_Icc.mp hℓ).2]
  simp only [MvPolynomial.C_mul, MvPolynomial.C_add]
  ring



end OddZetaFour.G46.Padic

