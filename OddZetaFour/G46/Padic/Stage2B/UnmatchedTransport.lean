import OddZetaFour.G46.Padic.Stage2B.CollisionUnmatched
import OddZetaFour.G46.Padic.Stage2B.CollisionHarmonic
import OddZetaFour.G46.Padic.Stage2B.CollisionGeometry

/-! Combine the ordinary unmatched evaluations before rescaling the near jet. -/

noncomputable section
open Polynomial Finset

namespace OddZetaFour.G46.Padic

theorem localQuotient_congruent_numerator {A B D : ℚ[X]} (j : ℕ) (hD : D.coeff 0 ≠ 0)
    (hAB : X^(j+1) ∣ A-B) : localQuotient A D j = localQuotient B D j := by
  let T := truncSeries (j+1) (localQuotient B D)
  have hQ : X^(j+1) ∣ A-D*T := by
    have he : A-D*T = (A-B)+(B-D*T) := by ring
    rw [he]
    exact dvd_add hAB (truncSeries_localQuotient_congruence B D hD (j+1))
  rw [localQuotient_eq_coeff_of_congruence A D T hD (j+1) hQ j (by omega)]
  exact (truncSeries_coeff _ _ _).trans (ite_eq_left (by omega))

private theorem collisionUnmatchedRaw_coeff (p d j : ℕ) :
    (collisionUnmatchedRaw p d).coeff j = if j < d then collisionUnmatchedCoeff p j else 0 := by
  simp only [collisionUnmatchedRaw,finsetSum_coeff,coeff_monomial]
  by_cases hj : j < d
  · rw [ite_eq_left hj,Finset.sum_eq_single_of_mem j (mem_range.mpr hj)]
    · simp
    · intro i _ hi
      simp [hi]
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ j := fun he => hj (he ▸ mem_range.mp hi)
    simp [hne]

/-- The unmatched term uses only the bottom `ra` coefficients even when the
combined raw jet has length `ra+5`, including the last collision class. -/
theorem collisionUnmatchedRaw_sum_quotients (A D : ℚ[X]) (p ra d : ℕ) (hp : 0 < p)
    (hr : 0 < ra) (hra : ra ≤ 10) (hd : ra ≤ d) (hD : D.coeff 0 ≠ 0) :
    (∑ k ∈ Icc 1 (p-1), 2*localQuotient A (D*(X-C (k : ℚ))^5) (ra-1)) =
      localQuotient (A*collisionUnmatchedRaw p d) D (ra-1) := by
  have hcongr : localQuotient (A*collisionUnmatchedRaw p ra) D (ra-1) =
      localQuotient (A*collisionUnmatchedRaw p d) D (ra-1) := by
    apply localQuotient_congruent_numerator _ hD
    rw [show ra-1+1=ra by omega,←mul_sub]
    apply dvd_mul_of_dvd_right _ A
    apply Polynomial.X_pow_dvd_iff.mpr
    intro j hj
    rw [coeff_sub,collisionUnmatchedRaw_coeff,collisionUnmatchedRaw_coeff,
      ite_eq_left hj,ite_eq_left (hj.trans_le hd),sub_self]
  rw [← hcongr,collisionUnmatchedRaw_eq_samples p ra hp hra,Finset.mul_sum,localQuotient_sum]
  apply Finset.sum_congr rfl
  intro k hk
  let U := (X-C (k : ℚ))^5
  have hk0 : (k : ℚ) ≠ 0 := by have := (mem_Icc.mp hk).1; positivity
  have hU : U.coeff 0 ≠ 0 := by
    simp only [U,coeff_zero_eq_eval_zero,eval_pow,eval_sub,eval_X,eval_C,zero_sub]
    exact pow_ne_zero _ (neg_ne_zero.mpr hk0)
  rw [localQuotient_mul_reciprocal_trunc _ _ _ _ hD hU,show ra-1+1=ra by omega,
    mul_left_comm A,localQuotient_C_mul]

/-- The unmatched centered interval of the actual collision, expressed as a
single Taylor multiplier on the normalized numerator. -/
theorem actual_collision_unmatched_local (n : ℕ) [Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (ha : 16*n < r.val) (f g : ℚ[X]) :
    let p := windowPrime n
    let c := collisionCaseAt n r.val
    let k := collisionCenterAddress n r.val
    let x := -(k : ℚ)
    let A := taylor x (pairTestNumerator n (normalization n/(p : ℚ)^6) f g)
    let D := taylor x (collisionRawDenominator n r.val) * (X-C (p : ℚ))^c.m
    (∑ u ∈ Ioo ((r.val : ℤ)-p) (r.val : ℤ), -2*principalFourthAt n f g k u) =
      (p : ℚ)^6*localQuotient (A*collisionUnmatchedRaw p c.dim) D (c.q-1) := by
  let p := windowPrime n
  let c := collisionCaseAt n r.val
  let k := collisionCenterAddress n r.val
  let l := collisionOtherAddress n r.val
  let x := -(k : ℚ)
  let a : ℤ := (r.val : ℤ)-p
  let N := pairTestNumerator n (normalization n/(p : ℚ)^6) f g
  let A := taylor x N
  let B := collisionRawDenominator n r.val * (X-C (-(l : ℚ)))^c.m
  let D := taylor x (collisionRawDenominator n r.val) * (X-C (p : ℚ))^c.m
  have hr : r.val ≤ 39*n/2 := by have := r.isLt; omega
  have hrp : r.val ≤ p := by unfold p windowPrime; omega
  have hp : 0 < p := by unfold p windowPrime; omega
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hkl : k = l+p := collisionAddresses_difference hr
  have hne : k ≠ l := by omega
  obtain ⟨hl,hk⟩ := collisionPole_addresses hr ha
  obtain ⟨hq,hm⟩ := collisionCaseAt_orders hr ha
  change poleOrder n k = c.q at hq
  change poleOrder n l = c.m at hm
  have hq0 : 0 < c.q := by cases c <;> decide
  have hq10 : c.q ≤ 10 := by cases c <;> decide
  have hqd : c.q ≤ c.dim := by unfold CollisionCase.dim; omega
  have hDL : (taylor x (collisionRawDenominator n r.val)).coeff 0 ≠ 0 := by
    rw [taylor_coeff_zero]
    exact (collisionRawDenominator_eval_unit hr ha).1
  have hD : D.coeff 0 ≠ 0 := by
    have hpow : ((X-C (p : ℚ))^c.m).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero,eval_pow,eval_sub,eval_X,eval_C,zero_sub]
      exact pow_ne_zero _ (neg_ne_zero.mpr hpQ)
    dsimp only [D]
    rw [mul_coeff_zero]
    exact mul_ne_zero hDL hpow
  have hTaylor : taylor x B = D := by
    have hx : x + (l : ℚ) = -(p : ℚ) := by dsimp [x]; rw [hkl,Nat.cast_add]; ring
    have hline : taylor x (X-C (-(l : ℚ))) = X-C (p : ℚ) := by
      calc
        _ = X + C x - C (-(l : ℚ)) := by rw [map_sub,taylor_X,taylor_C]
        _ = X + C (x + (l : ℚ)) := by simp only [C_add,C_neg,sub_neg_eq_add,add_assoc]
        _ = _ := by rw [hx,C_neg,sub_eq_add_neg]
    simp only [B,taylor_mul,taylor_pow,hline,D]
  have hAcenter : (a : ℚ)-(center n : ℚ) = x := by
    dsimp [a,x,k,collisionCenterAddress,p]
    push_cast [Nat.cast_sub (show r.val ≤ windowPrime n from hrp)]
    ring
  have hcoeff (i : Fin c.q) : localPrincipal n k (i.val+1) f g =
      (p : ℚ)^6 * localQuotient A D (c.q-1-i.val) := by
    have h := frozen_slot_scaled n k l (i.val+1) hk hl hne (by omega) f g
    change (if i.val+1 ≤ poleOrder n k then _ else _) = (p : ℚ)^6 * _ at h
    rw [hq,ite_eq_left (by have := i.isLt; omega : i.val+1 ≤ c.q)] at h
    unfold pairSlot at h
    rw [hm,ite_eq_left (by have := i.isLt; omega : i.val+1 ≤ c.q),
      show c.q-(i.val+1)=c.q-1-i.val by omega] at h
    change _ = _ * localQuotient A (taylor x B) _ at h
    rwa [hTaylor] at h
  change (∑ u ∈ Ioo a (r.val : ℤ), -2*principalFourthAt n f g k u) = _
  rw [← collisionUnmatchedRaw_sum_quotients A D p c.q c.dim hp hq0 hq10 hqd hD, Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun (j : ℕ) _ => a+(j : ℤ))
  · intro j hj
    obtain ⟨jlo,jhi⟩ := mem_Icc.mp hj
    exact mem_Ioo.mpr (by dsimp [a]; omega)
  · intro i hi j hj he
    omega
  · intro u hu
    obtain ⟨ulo,uhi⟩ := mem_Ioo.mp hu
    refine ⟨(u-a).toNat, mem_Icc.mpr ?_, ?_⟩
    · dsimp [a] at ulo ⊢; omega
    · omega
  · intro j hj
    let u : ℤ := a+(j : ℤ)
    let y : ℚ := (u : ℚ)-(center n : ℚ)
    have hy : y = x+(j : ℚ) := by
      dsimp only [u,y]
      push_cast
      linarith only [hAcenter]
    have hjQ : (j : ℚ) ≠ 0 := by have := (mem_Icc.mp hj).1; positivity
    have hxy : x ≠ y := by
      intro he
      exact hjQ (by rw [← he] at hy; linarith)
    have hPoly : taylor x (X-C y) = X-C (j : ℚ) := by
      rw [map_sub,taylor_X,taylor_C,hy,C_add]
      ring
    have hterm := ordinary_sample_residue_transfer N B x y c.q hq0 hq10 hxy
      (hTaylor.symm ▸ hD)
    rw [taylor_mul,taylor_pow,hPoly,hTaylor] at hterm
    have hHas : principalFourthAt n f g k u = (p : ℚ)^6 *
        principalHasseFour y x c.q (fun i => localQuotient A D (c.q-1-i.val)) := by
      rw [principalFourthAt_eq_Hasse]
      change principalHasseFour y x (poleOrder n k) _ = _
      have hsize := congrArg (fun m : ℕ => principalHasseFour y x m
        (fun i => localPrincipal n k (i.val+1) f g)) hq
      rw [hsize]
      unfold principalHasseFour
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change localPrincipal n k (i.val+1) f g * _ = _
      rw [hcoeff i,mul_assoc]
    change (p : ℚ)^6*(2*localQuotient A (D*(X-C (j : ℚ))^5) (c.q-1)) =
      -2*principalFourthAt n f g k u
    rw [hterm,hHas]
    ring

end OddZetaFour.G46.Padic
