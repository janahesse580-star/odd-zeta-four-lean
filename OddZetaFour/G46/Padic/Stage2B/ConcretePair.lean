import OddZetaFour.G46.Padic.Stage2B.PairResidues
import OddZetaFour.G46.Padic.RegularPrincipal
import Mathlib.Algebra.Polynomial.Lifts

/-! The two-root quotient of the frozen G46 kernel at actual pole addresses. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

def pairPoleFactor (n k : ℕ) : ℚ[X] := (X + C (k : ℚ)) ^ poleOrder n k

def pairFarFactor (n k l : ℕ) : ℚ[X] :=
  ∏ t ∈ ((kernelPoleSet n).erase k).erase l, pairPoleFactor n t

theorem pairFarFactor_comm (n k l : ℕ) : pairFarFactor n k l = pairFarFactor n l k := by
  unfold pairFarFactor
  have h : ((kernelPoleSet n).erase k).erase l = ((kernelPoleSet n).erase l).erase k := by
    ext t
    simp only [Finset.mem_erase]
    tauto
  rw [h]

theorem regularDenominator_pairFarFactor (n k l : ℕ) (hk : k ∈ kernelPoleSet n)
    (hl : l ∈ kernelPoleSet n) (hne : k ≠ l) :
    regularDenominator n k = pairFarFactor n k l * pairPoleFactor n l := by
  have hl' : l ∈ (kernelPoleSet n).erase k := mem_erase.mpr ⟨hne.symm,hl⟩
  rw [regularDenominator_eq_erase n k hk, pairFarFactor, mul_comm]
  simpa only [kernelPoleOrder_eq_poleOrder, pairPoleFactor] using
    (Finset.mul_prod_erase ((kernelPoleSet n).erase k) (pairPoleFactor n) hl').symm

def pairTestNumerator (n : ℕ) (c : ℚ) (f g : ℚ[X]) : ℚ[X] :=
  C c * numerator n * (f*g).comp (X+C (center n : ℚ))

theorem pairTestNumerator_integral (n : ℕ) (S : Subring ℚ) (c : ℚ) (f g : ℚ[X])
    (hc : c ∈ S) (hf : PolyInSubring S f) (hg : PolyInSubring S g) :
    PolyInSubring S (pairTestNumerator n c f g) :=
  polyInSubring_mul (polyInSubring_mul (polyInSubring_C hc) (numerator_integral n S))
    (polyInSubring_comp (polyInSubring_mul hf hg)
      (polyInSubring_add polyInSubring_X (polyInSubring_C (natCast_mem S _))))

theorem localPrincipal_pairLaurentCoeff (n k l : ℕ) (hk : k ∈ kernelPoleSet n)
    (hl : l ∈ kernelPoleSet n) (hne : k ≠ l) (f g : ℚ[X]) (i : Fin (poleOrder n k)) :
    localPrincipal n k (i.val+1) f g =
    pairLaurentCoeff (pairTestNumerator n (normalization n) f g) (pairFarFactor n k l)
      (-(k : ℚ)) (-(l : ℚ)) (poleOrder n k) (poleOrder n l) i := by
  unfold localPrincipal pairLaurentCoeff pairTestNumerator
  rw [regularDenominator_pairFarFactor n k l hk hl hne]
  simp only [pairPoleFactor,C_neg,sub_neg_eq_add, Nat.sub_sub,add_comm i.val 1]

theorem pair_far_eval_ne_zero (n k l : ℕ) :
    (pairFarFactor n k l).eval (-(k : ℚ)) ≠ 0 := by
  rw [pairFarFactor,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  have htk := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
  simp only [pairPoleFactor,eval_pow,eval_add,eval_X,eval_C]
  apply pow_ne_zero
  intro hz
  exact htk (by exact_mod_cast (show (t : ℚ) = k by linarith))

/-- Clear precisely the two principal parts of the actual frozen kernel.
Every other pole remains in the common far factor. -/
theorem frozen_pair_principal_clearing (n k l : ℕ) (hk : k ∈ kernelPoleSet n)
    (hl : l ∈ kernelPoleSet n) (hne : k ≠ l) (f g : ℚ[X]) :
    let a := -(k : ℚ)
    let b := -(l : ℚ)
    let ra := poleOrder n k
    let rb := poleOrder n l
    let u := fun i : Fin ra => localPrincipal n k (i.val+1) f g
    let v := fun i : Fin rb => localPrincipal n l (i.val+1) f g
    ∃ W : ℚ[X], pairTestNumerator n (normalization n) f g =
      pairFarFactor n k l * (clearedPrincipalSide a b ra rb u + clearedPrincipalSide b a rb ra v) +
      (pairPoleFactor n k * pairPoleFactor n l) * W := by
  dsimp only
  have hab : -(k : ℚ) ≠ -(l : ℚ) := by
    intro h
    exact hne (by exact_mod_cast (neg_injective h))
  have hDa := pair_far_eval_ne_zero n k l
  have hDb : (pairFarFactor n k l).eval (-(l : ℚ)) ≠ 0 := by
    rw [pairFarFactor_comm n k l]
    exact pair_far_eval_ne_zero n l k
  have hu := fun i => localPrincipal_pairLaurentCoeff n k l hk hl hne f g i
  have hv := fun i => localPrincipal_pairLaurentCoeff n l k hl hk hne.symm f g i
  simp_rw [hu,hv,← pairFarFactor_comm n k l]
  simpa only [pairPoleFactor,C_neg,sub_neg_eq_add] using
    exists_paired_laurent_clearing (pairTestNumerator n (normalization n) f g)
      (pairFarFactor n k l) (-(k : ℚ)) (-(l : ℚ)) (poleOrder n k) (poleOrder n l) hab hDa hDb

theorem pairFarFactor_eval_inverse_mem (p n k l : ℕ) [Fact p.Prime]
    (hsep : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (p : ℤ) ∣ (t : ℤ)-k) :
    ((pairFarFactor n k l).eval (-(k : ℚ)))⁻¹ ∈ sixGateIntegralRing p := by
  rw [pairFarFactor,eval_prod,← Finset.prod_inv_distrib]
  apply (sixGateIntegralRing p).prod_mem
  intro t ht
  simp only [pairPoleFactor,eval_pow,eval_add,eval_X,eval_C,← inv_pow]
  have hne : (t : ℤ)-k ≠ 0 := by
    have := (mem_erase.mp (mem_erase.mp ht).2).1
    omega
  have hval : padicValRat p (((t : ℤ)-k : ℤ) : ℚ) = 0 := by
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd (hsep t ht)]
    rfl
  have hnq : (((t : ℤ)-k : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hne
  rw [add_comm,← sub_eq_add_neg]
  exact (sixGateIntegralRing p).pow_mem
    (by simpa using sixGateIntegralRing_inv_of_unit p _ hnq hval) _

theorem pairFarFactor_eval_val (p n k l : ℕ) [Fact p.Prime]
    (hsep : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (p : ℤ) ∣ (t : ℤ)-k) :
    padicValRat p ((pairFarFactor n k l).eval (-(k : ℚ))) = 0 := by
  let S := sixGateIntegralRing p
  have hv : ((pairFarFactor n k l).eval (-(k : ℚ))) ∈ S := by
    rw [pairFarFactor,eval_prod]
    apply S.prod_mem
    intro t _
    simp only [pairPoleFactor,eval_pow,eval_add,eval_X,eval_C]
    exact S.pow_mem (S.add_mem (S.neg_mem (natCast_mem S _)) (natCast_mem S _)) _
  have hi := pairFarFactor_eval_inverse_mem p n k l hsep
  change 0 ≤ padicValRat p ((pairFarFactor n k l).eval (-(k : ℚ))) at hv
  change 0 ≤ padicValRat p (((pairFarFactor n k l).eval (-(k : ℚ)))⁻¹) at hi
  rw [padicValRat.inv] at hi
  omega

def pairFarFactorLift (S : Subring ℚ) (n k l : ℕ) : S[X] :=
  ∏ t ∈ ((kernelPoleSet n).erase k).erase l, (X+C (t : S))^poleOrder n t

theorem pairFarFactorLift_map (S : Subring ℚ) (n k l : ℕ) :
    (pairFarFactorLift S n k l).map S.subtype = pairFarFactor n k l := by
  unfold pairFarFactorLift pairFarFactor pairPoleFactor
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X]
  apply Finset.prod_congr rfl
  intro t _
  have ht : Polynomial.map S.subtype (C (t : S)) = C (t : ℚ) := by
    rw [Polynomial.map_C, map_natCast]
  rw [ht]

private theorem pairFarFactorLift_eval_unit (p n k l : ℕ) [Fact p.Prime]
    (hsep : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (p : ℤ) ∣ (t : ℤ)-k) :
    IsUnit ((pairFarFactorLift (sixGateIntegralRing p) n k l).eval (-(k : sixGateIntegralRing p))) := by
  let S := sixGateIntegralRing p
  let x : S := (pairFarFactorLift S n k l).eval (-(k : S))
  have hval : (x : ℚ) = (pairFarFactor n k l).eval (-(k : ℚ)) := by
    have h := eval₂_at_apply (p := pairFarFactorLift S n k l) S.subtype (-(k : S))
    change eval₂ S.subtype (S.subtype (-(k : S))) (pairFarFactorLift S n k l) = (x : ℚ) at h
    rw [← eval_map,pairFarFactorLift_map,map_neg,map_natCast] at h
    exact h.symm
  have hinv : (x : ℚ)⁻¹ ∈ S := by
    rw [hval]
    exact pairFarFactor_eval_inverse_mem p n k l hsep
  have hn : (x : ℚ) ≠ 0 := by rw [hval]; exact pair_far_eval_ne_zero n k l
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,hinv⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩

theorem normalization_div_window_prime_pow_six_mem (n : ℕ) [hp : Fact (windowPrime n).Prime] :
    normalization n / (windowPrime n : ℚ)^6 ∈ sixGateIntegralRing (windowPrime n) := by
  let p := windowPrime n
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  change 0 ≤ padicValRat p (normalization n / (p : ℚ)^6)
  rw [padicValRat.div (kernelNormalization_ne_zero n) (pow_ne_zero _ hp0),
    normalization_val hp.out, padicValRat.pow, padicValRat.self hp.out.one_lt]
  norm_num

theorem collision_proper_pair_numerator_integral_orders (n k l ra rb : ℕ)
    [hp : Fact (windowPrime n).Prime]
    (hne : k ≠ l)
    (ha : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-k)
    (hb : ∀ t ∈ ((kernelPoleSet n).erase l).erase k, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-l)
    (T : ℚ[X]) (hT : PolyInSubring (sixGateIntegralRing (windowPrime n)) T) :
    PolyInSubring (sixGateIntegralRing (windowPrime n))
      (pairLaurentNumerator T (pairFarFactor n k l) (-(k : ℚ)) (-(l : ℚ)) ra rb) := by
  let p := windowPrime n
  let S := sixGateIntegralRing p
  have hLift : T ∈ lifts S.subtype := (lifts_iff_coeff_lifts T).mpr fun i => ⟨⟨_,hT i⟩,rfl⟩
  obtain ⟨A,hA⟩ := (mem_lifts T).mp hLift
  let D := pairFarFactorLift S n k l
  have hab : (-(k : S) : ℚ) ≠ (-(l : S) : ℚ) := by
    change -(k : ℚ) ≠ -(l : ℚ)
    intro h
    exact hne (by exact_mod_cast (neg_injective h))
  have hda : IsUnit (D.eval (-(k : S))) := pairFarFactorLift_eval_unit p n k l ha
  have hd : pairFarFactorLift S n k l = pairFarFactorLift S n l k := by
    apply Polynomial.map_injective S.subtype S.subtype_injective
    rw [pairFarFactorLift_map,pairFarFactorLift_map,pairFarFactor_comm n k l]
  have hdb : IsUnit (D.eval (-(l : S))) := by
    rw [show D = _ from hd]
    exact pairFarFactorLift_eval_unit p n l k hb
  have h := paired_laurent_numerator_integral p A D (-(k : S)) (-(l : S))
    ra rb hab hda hdb
  rw [hA,show D.map S.subtype = pairFarFactor n k l from pairFarFactorLift_map S n k l] at h
  exact h

theorem collision_proper_pair_numerator_integral (n k l : ℕ) [hp : Fact (windowPrime n).Prime]
    (hne : k ≠ l)
    (ha : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-k)
    (hb : ∀ t ∈ ((kernelPoleSet n).erase l).erase k, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-l)
    (T : ℚ[X]) (hT : PolyInSubring (sixGateIntegralRing (windowPrime n)) T) :
    PolyInSubring (sixGateIntegralRing (windowPrime n))
      (pairLaurentNumerator T (pairFarFactor n k l) (-(k : ℚ)) (-(l : ℚ))
        (poleOrder n k) (poleOrder n l)) :=
  collision_proper_pair_numerator_integral_orders n k l _ _ hne ha hb T hT

theorem normalized_collision_numerator_integral (n k l : ℕ) [hp : Fact (windowPrime n).Prime]
    (hne : k ≠ l)
    (ha : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-k)
    (hb : ∀ t ∈ ((kernelPoleSet n).erase l).erase k, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-l)
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    PolyInSubring (sixGateIntegralRing (windowPrime n))
      (pairLaurentNumerator (pairTestNumerator n (normalization n / (windowPrime n : ℚ)^6) f g)
        (pairFarFactor n k l) (-(k : ℚ)) (-(l : ℚ)) (poleOrder n k) (poleOrder n l)) := by
  apply collision_proper_pair_numerator_integral n k l hne ha hb
  exact pairTestNumerator_integral n _ _ f g (normalization_div_window_prime_pow_six_mem n) hf hg

/-- A rational exact quotient by a monic local-ring polynomial stays integral.
In the two-pole clearing identity this applies to the numerator of the
regular far-denominator part after subtracting both principal parts. -/
theorem exact_monic_quotient_integral (S : Subring ℚ) (Q W : ℚ[X]) (M : S[X])
    (hQ : PolyInSubring S Q) (hm : M.Monic) (he : Q = M.map S.subtype * W) :
    PolyInSubring S W := by
  have hLift : Q ∈ lifts S.subtype := (lifts_iff_coeff_lifts Q).mpr fun i => ⟨⟨_,hQ i⟩,rfl⟩
  obtain ⟨A,hA⟩ := (mem_lifts Q).mp hLift
  let N := M.map S.subtype
  have hN : N.Monic := hm.map _
  have h0 : Q %ₘ N = 0 := (modByMonic_eq_zero_iff_dvd hN).mpr ⟨W,he⟩
  have hcancel := modByMonic_add_div Q N
  rw [h0,zero_add] at hcancel
  have hw : W = (A /ₘ M).map S.subtype := by
    rw [map_divByMonic _ hm,hA]
    exact mul_left_cancel₀ hN.ne_zero (he.symm.trans hcancel.symm)
  intro i
  rw [hw,coeff_map]
  exact ((A /ₘ M).coeff i).property

end OddZetaFour.G46.Padic
