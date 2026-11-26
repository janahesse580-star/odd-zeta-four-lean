import OddZetaFour.G46.Padic.PairedResidue
import OddZetaFour.G46.Identity.Taylor

/-! Truncated Taylor quotients and clearing denominators at two distinct roots. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

def truncSeries (m : ℕ) (u : ℕ → ℚ) : ℚ[X] :=
  ∑ l : Fin m, monomial (m-1-l.val) (u (m-1-l.val))

theorem truncSeries_coeff (m j : ℕ) (u : ℕ → ℚ) :
    (truncSeries m u).coeff j = if j < m then u j else 0 := by
  unfold truncSeries
  rw [finsetSum_coeff]
  by_cases hj : j < m
  · let l : Fin m := ⟨m-1-j, by omega⟩
    have hl : m-1-l.val = j := by dsimp [l]; omega
    rw [ite_eq_left hj, Finset.sum_eq_single l]
    · simp [hl]
    · intro a _ hne
      have hne' : m-1-a.val ≠ j := by
        intro he
        apply hne
        apply Fin.ext
        have := a.isLt
        omega
      simp [coeff_monomial, hne']
    · simp
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro a _
    have h : m-1-a.val ≠ j := by have := a.isLt; omega
    simp [coeff_monomial, h]

theorem truncSeries_localQuotient_congruence (A D : ℚ[X]) (hD : D.coeff 0 ≠ 0) (m : ℕ) :
    X^m ∣ A-D*truncSeries m (localQuotient A D) := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub, sub_eq_zero, mul_comm D, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (truncSeries m (localQuotient A D)).coeff i * D.coeff j),
    Finset.sum_range_succ, Nat.sub_self, ← Fin.sum_univ_eq_sum_range]
  have hs : (∑ i : Fin j, (truncSeries m (localQuotient A D)).coeff i.val * D.coeff (j-i.val)) =
      ∑ i : Fin j, D.coeff (j-i.val) * localQuotient A D i.val := by
    apply Finset.sum_congr rfl
    intro i _
    rw [truncSeries_coeff, ite_eq_left (i.isLt.trans hj), mul_comm]
  rw [hs, truncSeries_coeff, ite_eq_left hj]
  have hq : localQuotient A D j * D.coeff 0 =
      A.coeff j - ∑ i : Fin j, D.coeff (j-i.val) * localQuotient A D i.val := by
    rw [localQuotient.eq_def, div_mul_cancel₀ _ hD]
  linarith only [hq]

theorem taylor_at_sub_linear (a : ℚ) : taylor a (X-C a) = X := by
  simp [taylor_X,taylor_C]

def pairLaurentCoeff (A D : ℚ[X]) (a b : ℚ) (ra rb : ℕ) (l : Fin ra) : ℚ :=
  localQuotient (taylor a A) (taylor a (D*(X-C b)^rb)) (ra-1-l.val)

theorem taylor_clearedLaurentSide (A D : ℚ[X]) (a b : ℚ) (ra rb : ℕ) :
    taylor a (clearedPrincipalSide a b ra rb (pairLaurentCoeff A D a b ra rb)) =
      truncSeries ra (localQuotient (taylor a A) (taylor a (D*(X-C b)^rb))) *
        taylor a ((X-C b)^rb) := by
  simp only [clearedPrincipalSide,truncSeries,map_sum,taylor_mul,taylor_C,taylor_pow,
    taylor_at_sub_linear, ← C_mul_X_pow_eq_monomial,Finset.sum_mul,pairLaurentCoeff,mul_assoc]

private theorem pairLaurent_other_dvd (b a : ℚ) (rb ra : ℕ) (v : Fin rb → ℚ) :
    (X-C a)^ra ∣ clearedPrincipalSide b a rb ra v := by
  unfold clearedPrincipalSide
  exact Finset.dvd_sum fun i _ => ⟨C (v i)*(X-C b)^(rb-1-i.val), by ring⟩

private theorem pairLaurent_difference_dvd (A D : ℚ[X]) (a b : ℚ) (ra rb : ℕ)
    (h : (taylor a (D*(X-C b)^rb)).coeff 0 ≠ 0) (v : Fin rb → ℚ) :
    (X-C a)^ra ∣ A-D*(clearedPrincipalSide a b ra rb (pairLaurentCoeff A D a b ra rb) +
      clearedPrincipalSide b a rb ra v) := by
  let Q := truncSeries ra (localQuotient (taylor a A) (taylor a (D*(X-C b)^rb)))
  have hQ := truncSeries_localQuotient_congruence (taylor a A) (taylor a (D*(X-C b)^rb)) h ra
  have hright0 := (taylorAlgHom a).toRingHom.map_dvd (pairLaurent_other_dvd b a rb ra v)
  change taylor a ((X-C a)^ra) ∣ taylor a (clearedPrincipalSide b a rb ra v) at hright0
  rw [taylor_pow,taylor_at_sub_linear] at hright0
  have hright : X^ra ∣ taylor a D*taylor a (clearedPrincipalSide b a rb ra v) :=
    dvd_mul_of_dvd_right hright0 _
  have hdiff : taylor a (A-D*(clearedPrincipalSide a b ra rb (pairLaurentCoeff A D a b ra rb) +
      clearedPrincipalSide b a rb ra v)) =
      (taylor a A-taylor a (D*(X-C b)^rb)*Q) -
        taylor a D*taylor a (clearedPrincipalSide b a rb ra v) := by
    rw [map_sub,taylor_mul,map_add,taylor_clearedLaurentSide,taylor_mul]
    simp only [Q, taylor_mul]
    ring
  have hz : X^ra ∣ taylor a (A-D*(clearedPrincipalSide a b ra rb (pairLaurentCoeff A D a b ra rb) +
      clearedPrincipalSide b a rb ra v)) := by
    rw [hdiff]
    exact dvd_sub hQ hright
  have hf := (taylorAlgHom (-a)).toRingHom.map_dvd hz
  change taylor (-a) (X^ra) ∣ taylor (-a) (taylor a _) at hf
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_pow,taylor_X,C_neg,sub_eq_add_neg] using hf

theorem exists_paired_laurent_clearing (A D : ℚ[X]) (a b : ℚ) (ra rb : ℕ)
    (hab : a ≠ b) (ha : D.eval a ≠ 0) (hb : D.eval b ≠ 0) :
    let u := pairLaurentCoeff A D a b ra rb
    let v := pairLaurentCoeff A D b a rb ra
    ∃ W : ℚ[X], A = D*(clearedPrincipalSide a b ra rb u + clearedPrincipalSide b a rb ra v) +
      ((X-C a)^ra*(X-C b)^rb)*W := by
  let u := pairLaurentCoeff A D a b ra rb
  let v := pairLaurentCoeff A D b a rb ra
  have ha' : (taylor a (D*(X-C b)^rb)).coeff 0 ≠ 0 := by
    rw [taylor_coeff_zero,eval_mul,eval_pow,eval_sub,eval_X,eval_C]; exact mul_ne_zero ha (pow_ne_zero _ (sub_ne_zero.mpr hab))
  have hb' : (taylor b (D*(X-C a)^ra)).coeff 0 ≠ 0 := by
    rw [taylor_coeff_zero,eval_mul,eval_pow,eval_sub,eval_X,eval_C]; exact mul_ne_zero hb (pow_ne_zero _ (sub_ne_zero.mpr hab.symm))
  have h₁ := pairLaurent_difference_dvd A D a b ra rb ha' v
  have h₂ := pairLaurent_difference_dvd A D b a rb ra hb' u
  rw [add_comm (clearedPrincipalSide b a rb ra v)] at h₂
  have hc : IsCoprime ((X-C a)^ra) ((X-C b)^rb) :=
    (Polynomial.pairwise_coprime_X_sub_C (s := fun x : ℚ => x) Function.injective_id hab).pow
  obtain ⟨W,hW⟩ := hc.mul_dvd h₁ h₂
  exact ⟨W,by linear_combination hW⟩

theorem clearedPrincipalSide_degree_lt (a b : ℚ) (ra rb : ℕ) (u : Fin ra → ℚ) :
    (clearedPrincipalSide a b ra rb u).degree < (ra+rb : ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  simp only [clearedPrincipalSide, finsetSum_coeff, coeff_C_mul]
  apply Finset.sum_eq_zero
  intro i _
  let L : ℚ[X] := (X-C a)^(ra-1-i.val)
  let R : ℚ[X] := (X-C b)^rb
  have hL : L.Monic := (monic_X_sub_C a).pow _
  have hR : R.Monic := (monic_X_sub_C b).pow _
  have hdeg : (L*R).natDegree = ra-1-i.val+rb := by
    rw [natDegree_mul hL.ne_zero hR.ne_zero]
    simp [L,R]
  have hi := i.isLt
  change u i * (L*R).coeff j = 0
  rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

def pairLaurentNumerator (A D : ℚ[X]) (a b : ℚ) (ra rb : ℕ) : ℚ[X] :=
  clearedPrincipalSide a b ra rb (pairLaurentCoeff A D a b ra rb) +
    clearedPrincipalSide b a rb ra (pairLaurentCoeff A D b a rb ra)

theorem paired_laurent_numerator_integral (p : ℕ) [Fact p.Prime]
    (A D : (sixGateIntegralRing p)[X]) (a b : sixGateIntegralRing p) (ra rb : ℕ)
    (hab : (a : ℚ) ≠ (b : ℚ))
    (hDa : IsUnit (D.eval a)) (hDb : IsUnit (D.eval b)) :
    PolyInSubring (sixGateIntegralRing p)
      (pairLaurentNumerator (A.map (sixGateIntegralRing p).subtype)
        (D.map (sixGateIntegralRing p).subtype) a b ra rb) := by
  let f := (sixGateIntegralRing p).subtype
  have hDa' : (D.map f).eval (a : ℚ) ≠ 0 := by
    rw [eval_map]
    change eval₂ f (f a) D ≠ 0
    rw [eval₂_at_apply]
    exact (hDa.map f).ne_zero
  have hDb' : (D.map f).eval (b : ℚ) ≠ 0 := by
    rw [eval_map]
    change eval₂ f (f b) D ≠ 0
    rw [eval₂_at_apply]
    exact (hDb.map f).ne_zero
  let u := pairLaurentCoeff (A.map f) (D.map f) a b ra rb
  let v := pairLaurentCoeff (A.map f) (D.map f) b a rb ra
  obtain ⟨W,hW⟩ := exists_paired_laurent_clearing (A.map f) (D.map f) a b ra rb hab hDa' hDb'
  intro k
  change (clearedPrincipalSide a b ra rb u + clearedPrincipalSide b a rb ra v).coeff k ∈ _
  refine proper_two_pole_numerator_coeff_mem p A D a b ra rb hDa hDb _ W hW ?_ k
  have hLa := (monic_X_sub_C (a : ℚ)).pow ra
  have hLb := (monic_X_sub_C (b : ℚ)).pow rb
  have hd : (((X-C (a : ℚ))^ra * (X-C (b : ℚ))^rb)).degree = (↑(ra+rb) : WithBot ℕ) := by
    rw [degree_eq_natDegree (hLa.mul hLb).ne_zero, natDegree_mul hLa.ne_zero hLb.ne_zero]
    simp
  rw [hd]
  have hva := clearedPrincipalSide_degree_lt (a : ℚ) b ra rb u
  have hvb := clearedPrincipalSide_degree_lt (b : ℚ) a rb ra v
  rw [Nat.add_comm rb ra] at hvb
  exact (degree_add_le _ _).trans_lt (max_lt hva hvb)

theorem paired_laurent_residue_mem (p : ℕ) [Fact p.Prime]
    (A D : (sixGateIntegralRing p)[X]) (a b : sixGateIntegralRing p) (ra rb : ℕ)
    (ha : 0 < ra) (hb : 0 < rb) (hab : (a : ℚ) ≠ (b : ℚ))
    (hDa : IsUnit (D.eval a)) (hDb : IsUnit (D.eval b)) :
    let A' := A.map (sixGateIntegralRing p).subtype
    let D' := D.map (sixGateIntegralRing p).subtype
    pairLaurentCoeff A' D' a b ra rb ⟨0,ha⟩ + pairLaurentCoeff A' D' b a rb ra ⟨0,hb⟩ ∈
      sixGateIntegralRing p := by
  have h := paired_laurent_numerator_integral p A D a b ra rb hab hDa hDb (ra+rb-1)
  rwa [pairLaurentNumerator,coeff_add,clearedPrincipalSide_top _ _ _ _ ha,
    show ra+rb-1 = rb+ra-1 by omega,clearedPrincipalSide_top _ _ _ _ hb] at h

end OddZetaFour.G46.Padic
