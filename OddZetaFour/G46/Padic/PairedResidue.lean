import OddZetaFour.G46.Padic.LocalExpansion

/-! Integral proper numerators over a folded two-pole class. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem proper_remainder_unique {A D M V W V' W' : ℚ[X]} (hm : M.Monic)
    (hc : IsCoprime M D) (hv : V.degree < M.degree) (hv' : V'.degree < M.degree)
    (h : A = D*V + M*W) (h' : A = D*V' + M*W') : V = V' := by
  have hd : M ∣ D*(V-V') := by
    refine ⟨W'-W,?_⟩
    linear_combination h' - h
  have h0 := (modByMonic_eq_zero_iff_dvd hm).mpr (hc.dvd_of_dvd_mul_left hd)
  have hb : (V-V').degree < M.degree := (degree_sub_le V V').trans_lt (max_lt hv hv')
  rw [(modByMonic_eq_self_iff hm).mpr hb] at h0
  exact sub_eq_zero.mp h0

/-- If rational principal parts of a folded class give a proper numerator,
every coefficient of that numerator belongs to the p-local ring. -/
theorem proper_two_pole_numerator_coeff_mem (p : ℕ) [Fact p.Prime]
    (A D : (sixGateIntegralRing p)[X]) (a b : sixGateIntegralRing p) (ra rb : ℕ)
    (ha : IsUnit (D.eval a)) (hb : IsUnit (D.eval b)) (V W : ℚ[X])
    (h : A.map (sixGateIntegralRing p).subtype = D.map (sixGateIntegralRing p).subtype * V +
      ((X-C (a : ℚ))^ra * (X-C (b : ℚ))^rb)*W)
    (hd : V.degree < (((X-C (a : ℚ))^ra * (X-C (b : ℚ))^rb)).degree) (k : ℕ) :
    V.coeff k ∈ sixGateIntegralRing p := by
  let S := sixGateIntegralRing p
  let f := S.subtype
  let M : S[X] := (X-C a)^ra * (X-C b)^rb
  have hm : M.Monic := ((monic_X_sub_C a).pow ra).mul ((monic_X_sub_C b).pow rb)
  have hMq : M.map f = (X-C (a : ℚ))^ra * (X-C (b : ℚ))^rb := by
    simp [M,f]
  have hc : IsCoprime D M :=
    (coprime_far_linear D a ha).pow_right.mul_right (coprime_far_linear D b hb).pow_right
  obtain ⟨V',W',heq,hdeg⟩ := exists_proper_two_pole_remainder A D a b ra rb ha hb
  change A = D*V' + M*W' at heq
  change V'.degree < M.degree at hdeg
  have heq' := congrArg (Polynomial.map f) heq
  simp only [Polynomial.map_add, Polynomial.map_mul] at heq'
  have hd' : V.degree < (M.map f).degree := hMq.symm ▸ hd
  have hd'' : (V'.map f).degree < (M.map f).degree := by
    rw [degree_map_eq_of_injective S.subtype_injective, degree_map_eq_of_injective S.subtype_injective]
    exact hdeg
  have h' : A.map f = D.map f * V + M.map f * W := by rw [hMq]; exact h
  have hv := proper_remainder_unique (hm.map f) (hc.symm.map (Polynomial.mapRingHom f))
    hd' hd'' h' heq'
  rw [hv, coeff_map]
  exact (V'.coeff k).property

/-- One family of principal coefficients after multiplication by the two-root
denominator. Index zero is the simple-pole coefficient. -/
def clearedPrincipalSide (a b : ℚ) (ra rb : ℕ) (u : Fin ra → ℚ) : ℚ[X] :=
  ∑ i : Fin ra, C (u i) * ((X-C a)^(ra-1-i.val) * (X-C b)^rb)

theorem clearedPrincipalSide_top (a b : ℚ) (ra rb : ℕ) (ha : 0 < ra) (u : Fin ra → ℚ) :
    (clearedPrincipalSide a b ra rb u).coeff (ra+rb-1) = u ⟨0, ha⟩ := by
  let i₀ : Fin ra := ⟨0,ha⟩
  have ht (i : Fin ra) :
      (((X-C a)^(ra-1-i.val) * (X-C b)^rb)).coeff (ra+rb-1) =
        if i = i₀ then 1 else 0 := by
    let L : ℚ[X] := (X-C a)^(ra-1-i.val)
    let R : ℚ[X] := (X-C b)^rb
    have hL : L.Monic := (monic_X_sub_C a).pow _
    have hR : R.Monic := (monic_X_sub_C b).pow _
    have hdeg : (L*R).natDegree = ra-1-i.val+rb := by
      rw [natDegree_mul hL.ne_zero hR.ne_zero]
      simp [L,R]
    change (L*R).coeff (ra+rb-1) = _
    have hi_lt := i.isLt
    by_cases hi : i = i₀
    · have hz : i.val = 0 := congrArg Fin.val hi
      have htop : (L*R).natDegree = ra+rb-1 := by omega
      rw [ite_eq_left hi,← htop, (hL.mul hR).coeff_natDegree]
    · have hz : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [ite_eq_right hi,coeff_eq_zero_of_natDegree_lt (by omega)]
  simp only [clearedPrincipalSide, finsetSum_coeff, coeff_C_mul, ht]
  rw [Finset.sum_eq_single i₀]
  · simp [i₀]
  · intro i _ hi
    simp [hi]
  · simp

/-- The sum of the two simple-pole coefficients is locally integral once the
cleared, proper principal numerator has been identified. -/
theorem paired_residues_mem (p : ℕ) [Fact p.Prime]
    (A D : (sixGateIntegralRing p)[X]) (a b : sixGateIntegralRing p) (ra rb : ℕ)
    (ha : 0 < ra) (hb : 0 < rb) (hDa : IsUnit (D.eval a)) (hDb : IsUnit (D.eval b))
    (u : Fin ra → ℚ) (v : Fin rb → ℚ) (W : ℚ[X])
    (h : A.map (sixGateIntegralRing p).subtype = D.map (sixGateIntegralRing p).subtype *
        (clearedPrincipalSide a b ra rb u + clearedPrincipalSide b a rb ra v) +
        ((X-C (a : ℚ))^ra * (X-C (b : ℚ))^rb)*W)
    (hd : (clearedPrincipalSide a b ra rb u + clearedPrincipalSide b a rb ra v).degree <
      (((X-C (a : ℚ))^ra * (X-C (b : ℚ))^rb)).degree) :
    u ⟨0,ha⟩ + v ⟨0,hb⟩ ∈ sixGateIntegralRing p := by
  have hm := proper_two_pole_numerator_coeff_mem p A D a b ra rb hDa hDb _ W h hd (ra+rb-1)
  rw [coeff_add, clearedPrincipalSide_top (a : ℚ) b ra rb ha u,
    show ra+rb-1 = rb+ra-1 by omega, clearedPrincipalSide_top (b : ℚ) a rb ra hb v] at hm
  exact hm

end OddZetaFour.G46.Padic
