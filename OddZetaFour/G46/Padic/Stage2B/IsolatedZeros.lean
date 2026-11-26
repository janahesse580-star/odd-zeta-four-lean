import OddZetaFour.G46.Padic.Stage2B.Isolated

/-! Stripping the exact numerator zeros at the isolated harmonic site. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

private def risingHits (a t : ℤ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun i => a+(i : ℤ)=t

private def strippedRising (a t : ℤ) (m : ℕ) : ℚ[X] :=
  ∏ i ∈ (range m).filter (fun i : ℕ => a+(i : ℤ)≠t), (X+C (((a+(i : ℤ))-t : ℤ) : ℚ))

private theorem taylor_rising_eq_strip (a t : ℤ) (m : ℕ) :
    taylor (-(t : ℚ)) (rising (a : ℚ) m) =
      X^(risingHits a t m).card * strippedRising a t m := by
  unfold rising
  change taylorAlgHom (-(t : ℚ)) (∏ i ∈ range m, (X+C ((a : ℚ)+(i : ℚ)))) = _
  rw [map_prod]
  have h (i : ℕ) :
      taylorAlgHom (-(t : ℚ)) (X+C ((a : ℚ)+(i : ℚ))) =
        X+C (((a+(i : ℤ))-t : ℤ) : ℚ) := by
    change taylor (-(t : ℚ)) (X+C ((a : ℚ)+(i : ℚ))) = _
    simp only [map_add, taylor_X, taylor_C, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    have he : C (-(t : ℚ))+C ((a : ℚ)+(i : ℚ)) = C ((a : ℚ)+(i : ℚ)-(t : ℚ)) := by
      rw [← map_add,show -(t : ℚ)+((a : ℚ)+(i : ℚ)) = (a : ℚ)+(i : ℚ)-(t : ℚ) by ring]
    simp only [map_add] at he
    rw [add_assoc,he]
  simp_rw [h]
  unfold strippedRising risingHits
  rw [← Finset.prod_filter_mul_prod_filter_not (range m) (fun i => a+(i : ℤ)=t)
    (fun i => X+C (((a+(i : ℤ))-t : ℤ) : ℚ))]
  congr 1
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro i hi
  simp [(mem_filter.mp hi).2]

private theorem risingHits_card (a t : ℤ) (m : ℕ) :
    (risingHits a t m).card =
      if (rising (a : ℚ) m).eval (-(t : ℚ)) = 0 then 1 else 0 := by
  have hhit : (rising (a : ℚ) m).eval (-(t : ℚ)) = 0 ↔ (risingHits a t m).Nonempty := by
    simp only [rising, eval_prod, prod_eq_zero_iff, eval_add, eval_X, eval_C,
      Finset.Nonempty, risingHits, mem_filter]
    refine exists_congr (fun i => and_congr_right fun _ => ?_)
    rw [neg_add_eq_zero]
    exact ⟨by intro h; exact_mod_cast h.symm, by intro h; exact_mod_cast h.symm⟩
  have hle : (risingHits a t m).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    have hai := (mem_filter.mp hi).2
    have haj := (mem_filter.mp hj).2
    omega
  by_cases hz : (rising (a : ℚ) m).eval (-(t : ℚ)) = 0
  · simp only [hz, ite_true]
    have := card_pos.mpr (hhit.mp hz)
    omega
  · rw [ite_eq_right hz, card_eq_zero]
    exact not_nonempty_iff_eq_empty.mp (fun h => hz (hhit.mpr h))

private theorem strippedRising_integral (p : ℕ) [Fact p.Prime] (a t : ℤ) (m : ℕ) :
    PolyInSubring (sixGateIntegralRing p) (strippedRising a t m) := by
  apply polyInSubring_prod
  intro i _
  exact polyInSubring_add polyInSubring_X (polyInSubring_C (intCast_mem _ _))

private theorem val_prod_units (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ a ∈ s, f a ≠ 0 ∧ padicValRat p (f a) = 0) :
    (∏ a ∈ s, f a) ≠ 0 ∧ padicValRat p (∏ a ∈ s, f a) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (mem_insert_self a s)
    have hs := ih (fun i hi => hf i (mem_insert_of_mem hi))
    rw [prod_insert ha]
    exact ⟨mul_ne_zero hfa.1 hs.1, by rw [padicValRat.mul hfa.1 hs.1, hfa.2, hs.2, add_zero]⟩

private theorem int_cast_valuation_unit (p : ℕ) [Fact p.Prime] (x : ℤ) (h : ¬ (p : ℤ) ∣ x) :
    (x : ℚ) ≠ 0 ∧ padicValRat p (x : ℚ) = 0 := by
  refine ⟨?_, ?_⟩
  · intro hz
    exact h ((show x=0 by exact_mod_cast hz) ▸ dvd_zero _)
  · rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h]
    rfl

private theorem strippedRising_zero_unit (p : ℕ) [Fact p.Prime] (a t : ℤ) (m : ℕ)
    (hu : ∀ i ∈ range m, a+(i : ℤ)≠t → ¬ (p : ℤ) ∣ a+(i : ℤ)-t) :
    (strippedRising a t m).coeff 0 ≠ 0 ∧ padicValRat p ((strippedRising a t m).coeff 0) = 0 := by
  simp only [strippedRising, coeff_zero_eq_eval_zero, eval_prod, eval_add, eval_X, eval_C, zero_add]
  apply val_prod_units
  intro i hi
  exact int_cast_valuation_unit p _ (hu i (mem_filter.mp hi).1 (mem_filter.mp hi).2)

private theorem int_not_dvd_abs_lt {p : ℕ} {x : ℤ} (hx : x ≠ 0)
    (hl : -(p : ℤ) < x) (hu : x < p) : ¬ (p : ℤ) ∣ x := by
  intro h
  have hd : p ∣ x.natAbs := by exact_mod_cast Int.dvd_natAbs.mpr h
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hx) (by omega) hd

private theorem int_not_dvd_negative_open {p : ℕ} {x : ℤ} (hl : -2*(p : ℤ) < x)
    (hu : x < -(p : ℤ)) : ¬ (p : ℤ) ∣ x := by
  rintro ⟨j,hj⟩
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg _
  by_cases h : j ≤ -2
  · have hm := mul_le_mul_of_nonneg_left h hp
    omega
  · have hm := mul_le_mul_of_nonneg_left (show (-1 : ℤ) ≤ j by omega) hp
    omega

private def leftStart (n : ℕ) (b : Fin 5) : ℤ := zeroStart b * (n : ℤ)+1
private def rightStart (n : ℕ) (b : Fin 5) : ℤ := 2*(center n : ℤ)-(zeroEnd b : ℤ)*(n : ℤ)
private def isolatedEvalAddress (n r : ℕ) : ℤ :=
  (center n : ℤ) + (windowPrime n-r : ℕ)

private theorem leftStart_interval (n : ℕ) (b : Fin 5) {i : ℕ} (hi : i < zeroLength b*n) :
    (-4 : ℤ)*n+1 ≤ leftStart n b + (i : ℤ) ∧ leftStart n b + (i : ℤ) ≤ 12*(n : ℤ) := by
  fin_cases b <;> norm_num [leftStart, zeroStart, zone_zeroLengths, zeroEnd] at hi ⊢ <;> omega

private theorem rightStart_interval (n : ℕ) (b : Fin 5) {i : ℕ} (hi : i < zeroLength b*n) :
    70*(n : ℤ)+2 ≤ rightStart n b + (i : ℤ) ∧ rightStart n b + (i : ℤ) ≤ 86*(n : ℤ)+1 := by
  fin_cases b <;> norm_num [rightStart, center, zeroStart, zone_zeroLengths, zeroEnd] at hi ⊢ <;> omega

private theorem isolatedEvalAddress_bounds {n r : ℕ} (hlo : 8*n < r) (hhi : r ≤ 16*n) :
    64*(n : ℤ)+2 ≤ isolatedEvalAddress n r ∧ isolatedEvalAddress n r ≤ 72*(n : ℤ)+1 := by
  unfold isolatedEvalAddress center windowPrime
  omega

theorem isolated_stripped_numerator (n r : ℕ) [hp : Fact (windowPrime n).Prime]
    (hlo : 8*n < r) (hhi : r ≤ 16*n) :
    ∃ P : ℚ[X], PolyInSubring (sixGateIntegralRing (windowPrime n)) P ∧
      P.coeff 0 ≠ 0 ∧ padicValRat (windowPrime n) (P.coeff 0) = 0 ∧
      taylor (-((center n : ℚ)+(windowPrime n-r : ℕ))) (numerator n) =
        X^(zeroMultiplicity n (windowPrime n-r)) * P := by
  let p := windowPrime n
  let S := sixGateIntegralRing p
  let t := isolatedEvalAddress n r
  let L := fun b : Fin 5 => strippedRising (leftStart n b) t (zeroLength b*n)
  let R := fun b : Fin 5 => strippedRising (rightStart n b) t (zeroLength b*n)
  let a := fun b : Fin 5 => (risingHits (rightStart n b) t (zeroLength b*n)).card
  let c : ℤ := (center n : ℤ)-t
  have hc : (c : ℚ) ≠ 0 ∧ padicValRat p (c : ℚ) = 0 := by
    apply int_cast_valuation_unit
    apply int_not_dvd_abs_lt
    all_goals dsimp [c,t,isolatedEvalAddress,p,windowPrime]; omega
  have ht : (t : ℚ) = (center n : ℚ)+(windowPrime n-r : ℕ) := by
    simp [t,isolatedEvalAddress]
  have hT := isolatedEvalAddress_bounds hlo hhi
  have huL (b : Fin 5) (i : ℕ) (hi : i ∈ range (zeroLength b*n)) :
      ¬ (p : ℤ) ∣ leftStart n b+(i : ℤ)-t := by
    obtain ⟨h1,h2⟩ := leftStart_interval n b (mem_range.mp hi)
    apply int_not_dvd_negative_open <;> dsimp [p,windowPrime,t] at * <;> omega
  have huR (b : Fin 5) (i : ℕ) (hi : i ∈ range (zeroLength b*n))
      (hne : rightStart n b+(i : ℤ) ≠ t) :
      ¬ (p : ℤ) ∣ rightStart n b+(i : ℤ)-t := by
    obtain ⟨h1,h2⟩ := rightStart_interval n b (mem_range.mp hi)
    apply int_not_dvd_abs_lt <;> dsimp [p,windowPrime,t] at * <;> omega
  have hLv (b : Fin 5) : (L b).coeff 0 ≠ 0 ∧ padicValRat p ((L b).coeff 0) = 0 :=
    strippedRising_zero_unit p _ _ _ (fun i hi _ => huL b i hi)
  have hRv (b : Fin 5) : (R b).coeff 0 ≠ 0 ∧ padicValRat p ((R b).coeff 0) = 0 :=
    strippedRising_zero_unit p _ _ _ (huR b)
  have hleft (b : Fin 5) : taylor (-(t : ℚ)) (leftZeroBlock n b) = L b := by
    have he : (risingHits (leftStart n b) t (zeroLength b*n)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact huL b i (mem_filter.mp hi).1 (by rw [(mem_filter.mp hi).2,sub_self]; exact dvd_zero _)
    have h := taylor_rising_eq_strip (leftStart n b) t (zeroLength b*n)
    rw [he,pow_zero,one_mul] at h
    simpa [leftZeroBlock, leftStart,L] using h
  have hright (b : Fin 5) : taylor (-(t : ℚ)) (rightZeroBlock n b) = X^(a b)*R b := by
    simpa [rightZeroBlock,rightStart,R,a] using
      taylor_rising_eq_strip (rightStart n b) t (zeroLength b*n)
  have hz : (∑ b : Fin 5, a b) = zeroMultiplicity n (windowPrime n-r) := by
    rw [← zeroMultiplicity_eq_right]
    apply Finset.sum_congr rfl
    intro b _
    have hcast : -(t : ℚ) = -((windowPrime n-r : ℕ) : ℚ)-(center n : ℚ) := by rw [ht]; ring
    have hstart : ((rightStart n b : ℤ) : ℚ) = 2*(center n : ℚ)-(zeroEnd b : ℚ)*n := by
      unfold rightStart
      push_cast
      ring
    unfold a
    rw [risingHits_card,hcast]
    simp only [rightZeroBlock,hstart]
    split_ifs <;> simp_all
  let P : ℚ[X] := (X+C (c : ℚ)) * ∏ b : Fin 5, L b*R b
  have hP : PolyInSubring S P := by
    apply polyInSubring_mul (polyInSubring_add polyInSubring_X (polyInSubring_C (intCast_mem _ _)))
    apply polyInSubring_prod
    intro b _
    exact polyInSubring_mul (strippedRising_integral p _ _ _) (strippedRising_integral p _ _ _)
  have hterms (b : Fin 5) :
      (L b).coeff 0*(R b).coeff 0 ≠ 0 ∧
        padicValRat p ((L b).coeff 0*(R b).coeff 0)=0 :=
    ⟨mul_ne_zero (hLv b).1 (hRv b).1, by
      rw [padicValRat.mul (hLv b).1 (hRv b).1,(hLv b).2,(hRv b).2,add_zero]⟩
  have hpv := val_prod_units p univ (fun b : Fin 5 => (L b).coeff 0*(R b).coeff 0)
    (fun b _ => hterms b)
  have hpcoeff : P.coeff 0 = (c : ℚ)*∏ b : Fin 5, (L b).coeff 0*(R b).coeff 0 := by
    simp only [P, coeff_zero_eq_eval_zero, eval_mul, eval_prod, eval_add, eval_X, eval_C,zero_add]
  refine ⟨P,hP,?_,?_,?_⟩
  · rw [hpcoeff]
    exact mul_ne_zero hc.1 hpv.1
  · rw [hpcoeff,padicValRat.mul hc.1 hpv.1,hc.2,hpv.2,add_zero]
  · rw [← ht]
    unfold numerator
    change taylorAlgHom (-(t : ℚ))
      ((X+C (center n : ℚ))*∏ b : Fin 5, leftZeroBlock n b * rightZeroBlock n b) = _
    rw [map_mul,map_prod]
    have hcenter : taylorAlgHom (-(t : ℚ)) (X+C (center n : ℚ)) = X+C (c : ℚ) := by
      change taylor (-(t : ℚ)) (X+C (center n : ℚ)) = _
      simp only [map_add,taylor_X,taylor_C, c, Int.cast_sub,Int.cast_natCast]
      rw [add_assoc,←C_add]
      congr 2 <;> ring
    rw [hcenter]
    simp_rw [map_mul, show ∀ b : Fin 5, taylorAlgHom (-(t : ℚ)) (leftZeroBlock n b) = L b from hleft,
      show ∀ b : Fin 5, taylorAlgHom (-(t : ℚ)) (rightZeroBlock n b) = X^(a b)*R b from hright,
      show ∀ b : Fin 5, L b*(X^(a b)*R b)=X^(a b)*(L b*R b) from fun _ => by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hz]
    simp only [P]
    ring

end OddZetaFour.G46.Padic
