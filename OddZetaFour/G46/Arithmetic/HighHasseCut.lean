import OddZetaFour.G46.Arithmetic.HighIsolated
import OddZetaFour.G46.Arithmetic.IsolatedHasseRate
import OddZetaFour.G46.Arithmetic.KernelTruncation

/-! Actual high-band isolated resonance and the truncation at its zero. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem cofactor_shift_inverse_high (n p k : ℕ) [Fact p.Prime]
    (hp : 46*n < p) (hk : k ∈ kernelPoleSet n) :
    ((taylor (-(p : ℚ)) (taylor (-(k : ℚ)) (regularDenominator n k))).coeff 0)⁻¹
      ∈ sixGateIntegralRing p := by
  let S := sixGateIntegralRing p
  rw [taylor_taylor, taylor_coeff_zero, regularDenominator_eq_erase n k hk,
    eval_prod, ← Finset.prod_inv_distrib]
  apply S.prod_mem
  intro a ha
  simp only [eval_pow, eval_add, eval_X, eval_C, ← inv_pow]
  have hnot : ¬ (p : ℤ) ∣ (a : ℤ)-k-p := by
    intro h
    have hd := dvd_add h (dvd_refl (p : ℤ))
    rw [sub_add_cancel] at hd
    exact high_band_pole_separated n p k hp hk a ha hd
  apply S.pow_mem
  have hshift : -(p : ℚ)+(-(k : ℚ))+(a : ℚ) = (((a : ℤ)-k-p : ℤ) : ℚ) := by
    push_cast
    ring
  change ((-(p : ℚ)+(-(k : ℚ))+(a : ℚ))⁻¹) ∈ S
  rw [hshift]
  apply sixGateIntegralRing_inv_of_unit
  · intro he
    have hz : (a : ℤ)-k-p = 0 := by exact_mod_cast he
    exact hnot (hz ▸ dvd_zero _)
  · rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hnot]
    rfl

/-- The resonant harmonic contribution of the reflected pole is the
fourth Hasse coefficient of the actual kernel at the near integer,
modulo a locally integral term. -/
theorem high_singular_as_hasse (n p r : ℕ) [Fact p.Prime]
    (hn : 0 < n) (hp : 46*n < p) (hr : r ≤ 23*n)
    (hk : center n-r ∈ kernelPoleSet n) (f g : ℚ[X])
    (hf : PolyInSubring (sixGateIntegralRing p) f)
    (hg : PolyInSubring (sixGateIntegralRing p) g)
    (hfe : f.comp (-X) = f) (hge : g.comp (-X) = g) :
    let k := center n-r
    let x := -(p : ℚ)
    let A := C (normalization n)*numerator n*(f*g).comp (X+C (center n : ℚ))
    let D := regularDenominator n k
    let m := poleOrder n k
    ∃ e : ℚ, ValAtLeast p 0 e ∧
      Padic.isolatedSingularMoment p n (center n+r) f g =
        localQuotient (taylor (x-(k : ℚ)) A)
          (((X+C x)^m)*(taylor (x-(k : ℚ)) D)) 4 + e := by
  let k := center n-r
  let x := -(p : ℚ)
  let S := sixGateIntegralRing p
  let A := C (normalization n)*numerator n*(f*g).comp (X+C (center n : ℚ))
  let D := regularDenominator n k
  let T := taylor (-(k : ℚ)) A
  let U := taylor (-(k : ℚ)) D
  let m := poleOrder n k
  have hsep := high_band_pole_separated n p k hp hk
  have hnorm : normalization n ∈ S :=
    (sixGateIntegralRing_mem_iff p _).mpr (normalization_high_band_val n p hn hp).ge
  have hAi : PolyInSubring S A := polyInSubring_mul
    (polyInSubring_mul (polyInSubring_C hnorm) (Padic.numerator_integral n S))
    (polyInSubring_comp (polyInSubring_mul hf hg)
      (polyInSubring_add polyInSubring_X (polyInSubring_C (natCast_mem S _))))
  have hT : PolyWeighted p T 0 0 := by
    intro j
    simpa only [zero_mul, sub_zero, ValAtLeast, Padic.AtLeast, T] using Padic.atLeast_of_integral p
      (polyInSubring_taylor hAi (S.neg_mem (natCast_mem S k)) j)
  have hU : PolyWeighted p U 0 0 := by
    intro j
    simpa only [zero_mul, sub_zero, ValAtLeast, Padic.AtLeast, U, D] using Padic.atLeast_of_integral p
      (Padic.regularCofactor_integral n p k hk j)
  have hU₀ : U.coeff 0 ≠ 0 := by
    dsimp [U,D]
    rw [regularDenominator_eq_erase n k hk]
    exact kernelLocalCofactor_ne_zero_coeff n k
  have hU₀i : ValAtLeast p 0 (U.coeff 0)⁻¹ := Padic.atLeast_of_integral p
    (Padic.regularCofactor_inv_mem n p k hk hsep)
  have hUxi : ValAtLeast p 0 ((taylor x U).coeff 0)⁻¹ := Padic.atLeast_of_integral p
    (cofactor_shift_inverse_high n p k hp hk)
  have hUx : (taylor x U).coeff 0 ≠ 0 := by
    apply Padic.local_cofactor_const_shift_not_zero n k hk x
    intro a ha he
    have hEq : (a : ℤ)-k = (p : ℤ) := by
      apply Rat.intCast_injective
      push_cast
      dsimp [x] at he
      linarith
    exact hsep a ha (hEq.symm ▸ dvd_refl _)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hx : x ≠ 0 := neg_ne_zero.mpr hp0
  have hxi : x ∈ S := S.neg_mem (natCast_mem S p)
  have hkref : kernelReflectedPole n k = center n+r := by
    unfold kernelReflectedPole k center
    omega
  have hmref : poleOrder n (center n+r) = m := by
    rw [← hkref, ← kernelPoleOrder_eq_poleOrder, kernel_pole_order_reflection,
      kernelPoleOrder_eq_poleOrder]
  have hsign (ℓ : ℕ) :
      -(Padic.reflectedSign ℓ) * (1/(p : ℚ)^(ℓ+4)) = 1/x^(ℓ+4) := by
    have hs : -(Padic.reflectedSign ℓ) = (-1 : ℚ)^(ℓ+4) := by
      norm_num [Padic.reflectedSign,pow_add]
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
      _ = _ := by rw [hsq,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ hp0)]
  have hsing : Padic.isolatedSingularMoment p n (center n+r) f g =
      ∑ ℓ ∈ Icc 1 m, ((ℓ+3).choose 4 : ℚ)*localQuotient T U (m-ℓ)*(1/x^(ℓ+4)) := by
    unfold Padic.isolatedSingularMoment
    rw [hmref, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    rw [← hkref, Padic.localPrincipal_reflected n k ℓ f g hfe hge hk (mem_Icc.mp hℓ).2,
      ← hsign]
    change -(((ℓ+3).choose 4 : ℚ)*(Padic.reflectedSign ℓ*localQuotient T U (m-ℓ))*
      (1/(p : ℚ)^(ℓ+4))) = _
    ring
  obtain ⟨e,he,h⟩ := isolated_principal_hasse_split p T U m x 0 hx hxi hT hU hU₀ hU₀i hUx hUxi
  refine ⟨e,he,?_⟩
  rw [hsing,h]
  simp only [T,U,A,D,m,x,k,taylor_taylor,sub_eq_add_neg]

/-- Squared-node jets at the resonant evaluation point in the high band. -/
def highNodeTest (p r a : ℕ) : ℚ[X] :=
  (X^2-C (((r : ℚ)-p)^2))^a

private theorem high_node_shift (n p r a b : ℕ) (hr : r ≤ 23*n) :
    taylor (-(p : ℚ)-((center n-r : ℕ) : ℚ))
      (((highNodeTest p r a)*(highNodeTest p r b)).comp (X+C (center n : ℚ))) =
      X^(a+b)*(X+C (2*((r : ℚ)-p)))^(a+b) := by
  let v : ℚ := (r : ℚ)-p
  have hc : r ≤ center n := by unfold center; omega
  have hcenter : -(p : ℚ)-((center n-r : ℕ) : ℚ)+(center n : ℚ) = v := by
    rw [Nat.cast_sub hc]
    dsimp [v]
    ring
  unfold highNodeTest
  rw [← pow_add, pow_comp, taylor_pow, sub_comp, pow_comp, X_comp, C_comp,
    map_sub, taylor_pow, map_add, taylor_X, taylor_C, add_assoc, ← C_add,
    hcenter, taylor_C]
  rw [show (X+C v)^2-C (v^2) = X*(X+C (2*v)) by simp only [map_pow, map_mul, map_ofNat]; ring, mul_pow]

/-- A polynomial test entry outside the head of the high-band local
block has integral singular contribution in the lifted square basis. -/
theorem high_singular_tail_integral (n p r a b : ℕ) [Fact p.Prime]
    (hn : 0 < n) (hp : 46*n < p) (hr : r ≤ 23*n)
    (hk : center n-r ∈ kernelPoleSet n)
    (hcut : 5-kernelEvalZeroCount n (-(p : ℤ)-(center n-r : ℕ)) ≤ a+b) :
    ValAtLeast p 0 (Padic.isolatedSingularMoment p n (center n+r)
      (highNodeTest p r a) (highNodeTest p r b)) := by
  let t : ℤ := -(p : ℤ)-(center n-r : ℕ)
  let f := highNodeTest p r a
  let g := highNodeTest p r b
  let S := sixGateIntegralRing p
  have hm (i : ℕ) : PolyInSubring S (highNodeTest p r i) := by
    unfold highNodeTest
    exact polyInSubring_pow (polyInSubring_sub (polyInSubring_pow polyInSubring_X 2)
      (polyInSubring_C (S.pow_mem (S.sub_mem (natCast_mem S r) (natCast_mem S p)) 2))) _
  have he (i : ℕ) : (highNodeTest p r i).comp (-X) = highNodeTest p r i := by
    unfold highNodeTest
    simp [pow_comp, sub_comp]
  obtain ⟨e,hei,h⟩ := high_singular_as_hasse n p r hn hp hr hk f g (hm a) (hm b) (he a) (he b)
  obtain ⟨A,hA,_,_⟩ := stripped_kernel_numerator_weighted n p t
  rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_natCast] at hA
  dsimp only [f,g] at h
  rw [taylor_mul, hA, high_node_shift n p r a b hr] at h
  rw [show X^(kernelEvalZeroCount n t) * A * (X^(a+b)*(X+C (2*((r : ℚ)-p)))^(a+b)) =
    X^(kernelEvalZeroCount n t+a+b)*(A*(X+C (2*((r : ℚ)-p)))^(a+b)) by
      rw [pow_add, ← mul_assoc]; ring] at h
  have hDx : (taylor (-(p : ℚ)-((center n-r : ℕ) : ℚ))
      (regularDenominator n (center n-r))).coeff 0 ≠ 0 := by
    rw [sub_eq_add_neg, ← taylor_taylor]
    apply Padic.local_cofactor_const_shift_not_zero n _ hk (-(p : ℚ))
    intro j hj h
    have hmod : (j : ℤ)-(center n-r : ℕ) = (p : ℤ) := by
      apply Rat.intCast_injective
      push_cast
      linarith
    exact high_band_pole_separated n p _ hp hk j hj (hmod.symm ▸ dvd_refl _)
  have hQ : (((X+C (-(p : ℚ)))^poleOrder n (center n-r)) *
      (taylor (-(p : ℚ)-((center n-r : ℕ) : ℚ)) (regularDenominator n (center n-r)))).coeff 0 ≠ 0 := by
    rw [mul_coeff_zero, coeff_X_add_C_pow]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (by
      exact_mod_cast (Fact.out : p.Prime).ne_zero))) hDx
  rw [Padic.localQuotient_X_pow _ _ hQ, ite_eq_right (by dsimp [t] at hcut ⊢; omega),
    zero_add] at h
  rwa [h]


private theorem high_polyWeighted_pow {p : ℕ} [Fact p.Prime] {F : ℚ[X]} {v : ℤ}
    (hF : PolyWeighted p F v 1) (j : ℕ) : PolyWeighted p (F^j) ((j : ℤ)*v) 1 := by
  induction j with
  | zero => simpa using polyWeighted_one p 1
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact polyWeighted_mul ih hF

/-- The signed head weight at the actual high-band resonance. The two
variations from the generic truncated estimate are the actual staircase
zero multiplicity and the total vanishing count modulo p. -/
theorem high_singular_slot_bound (n p r a b : ℕ) [Fact p.Prime]
    (hn : 0 < n) (hp : 46*n < p) (hr : r ≤ 23*n)
    (hk : center n-r ∈ kernelPoleSet n) :
    let k := center n-r
    let t : ℤ := -(p : ℤ)-k
    let m := poleOrder n k
    let s := truncatedIsolatedSlot m (kernelEvalZeroCount n t)
    let z := (numeratorAliasCount n p t : ℤ)
    DoubledValAtLeast p (s a 0 z+s b 0 z) (Padic.isolatedSingularMoment p n (center n+r)
      (highNodeTest p r a) (highNodeTest p r b)) := by
  let k := center n-r
  let t : ℤ := -(p : ℤ)-k
  let f := highNodeTest p r a
  let g := highNodeTest p r b
  let S := sixGateIntegralRing p
  let m := poleOrder n k
  let y := kernelEvalZeroCount n t
  let z := (numeratorAliasCount n p t : ℤ)
  let F : ℚ[X] := X+C (2*((r : ℚ)-p))
  let U := taylor (t : ℚ) (regularDenominator n k)
  let Q : ℚ[X] := (X+C (-(p : ℚ)))^m * U
  have ht : (t : ℚ) = -(p : ℚ)-(k : ℚ) := by simp [t]
  have hm (i : ℕ) : PolyInSubring S (highNodeTest p r i) := by
    unfold highNodeTest
    exact polyInSubring_pow (polyInSubring_sub (polyInSubring_pow polyInSubring_X 2)
      (polyInSubring_C (S.pow_mem (S.sub_mem (natCast_mem S r) (natCast_mem S p)) 2))) _
  have he (i : ℕ) : (highNodeTest p r i).comp (-X) = highNodeTest p r i := by
    simp [highNodeTest, pow_comp, sub_comp]
  obtain ⟨e,hei,h⟩ := high_singular_as_hasse n p r hn hp hr hk f g (hm a) (hm b) (he a) (he b)
  obtain ⟨A,hA,hwA,_⟩ := stripped_kernel_numerator_weighted n p t
  rw [ht] at hA
  dsimp only [f,g] at h
  rw [taylor_mul, hA, high_node_shift n p r a b hr] at h
  have hformula : Padic.isolatedSingularMoment p n (center n+r) f g =
      isolatedHasseWeight y a b (A*F^(a+b)) Q+e := by
    rw [h, isolatedHasseWeight]
    suffices X^y*A*(X^(a+b)*F^(a+b)) = X^(y+a+b)*(A*F^(a+b)) by
      rw [← this]
      dsimp only [Q,U]
      rw [ht]
    rw [pow_add, ← mul_assoc]
    ring
  have hA' : PolyWeighted p A (z-(y : ℤ)) 1 := by
    simpa only [normalization_high_band_val n p hn hp, zero_add] using hwA
  have hF : PolyWeighted p F 0 1 := by
    have hF' : F = X+C (((2*((r : ℤ)-p) : ℤ)) : ℚ) := by simp [F]
    rw [hF']
    exact polyWeighted_linear_int_slope _ _ zero_le_one
  have hAF : PolyWeighted p (A*F^(a+b)) (0+z-(y : ℤ)) 1 := by
    simpa only [mul_zero, add_zero, zero_add] using polyWeighted_mul hA' (high_polyWeighted_pow hF (a+b))
  have hU : PolyInSubring S U := by
    dsimp [U]
    rw [ht,sub_eq_add_neg,← taylor_taylor]
    exact polyInSubring_taylor (Padic.regularCofactor_integral n p k hk)
      (S.neg_mem (natCast_mem S p))
  have hUw : PolyWeighted p U 0 1 := by
    intro j
    exact valAtLeast_mono (Padic.atLeast_of_integral p (hU j)) (by simp)
  have hUi : (U.coeff 0)⁻¹ ∈ S := by
    dsimp [U]
    rw [ht,sub_eq_add_neg,← taylor_taylor]
    exact cofactor_shift_inverse_high n p k hp hk
  have hUval : padicValRat p (U.coeff 0) = 0 := by
    have hp₀ := (sixGateIntegralRing_mem_iff p _).mp (hU 0)
    have hpi := (sixGateIntegralRing_mem_iff p _).mp hUi
    rw [padicValRat.inv] at hpi
    omega
  have hUnz : U.coeff 0 ≠ 0 := by
    dsimp [U]
    rw [ht,sub_eq_add_neg,← taylor_taylor]
    apply Padic.local_cofactor_const_shift_not_zero n k hk (-(p : ℚ))
    intro j hj h
    have hEq : (j : ℤ)-k = (p : ℤ) := by
      apply Rat.intCast_injective
      push_cast
      linarith
    exact high_band_pole_separated n p k hp hk j hj (hEq.symm ▸ dvd_refl _)
  have hDP : PolyWeighted p (X+C (-(p : ℚ))) 1 1 := by
    simpa only [Int.cast_neg, Int.cast_natCast, dvd_neg, dvd_refl, ite_true] using
      (polyWeighted_linear_int (p := p) (-(p : ℤ)))
  have hQw : PolyWeighted p Q (m : ℤ) 1 := by
    simpa only [mul_one, add_zero] using polyWeighted_mul (high_polyWeighted_pow hDP m) hUw
  have hQc : Q.coeff 0 = (-(p : ℚ))^m * U.coeff 0 := by
    simp [Q, coeff_zero_eq_eval_zero]
  have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpneg := pow_ne_zero m (neg_ne_zero.mpr hpne)
  have hQnz : Q.coeff 0 ≠ 0 := by rw [hQc]; exact mul_ne_zero hpneg hUnz
  have hQi : ValAtLeast p (-(m : ℤ)) (Q.coeff 0)⁻¹ := by
    right
    rw [hQc, padicValRat.inv, padicValRat.mul hpneg hUnz, padicValRat.pow, padicValRat.neg,
      padicValRat.self (Fact.out : p.Prime).one_lt, hUval, mul_one, add_zero]
  change DoubledValAtLeast p (truncatedIsolatedSlot m y a 0 z+truncatedIsolatedSlot m y b 0 z)
    (Padic.isolatedSingularMoment p n (center n+r) f g)
  rw [hformula]
  exact truncated_isolated_slot_bound p m y a b 0 z _ Q e hQnz hAF hQw hQi hei

end OddZetaFour.G46.Arithmetic
