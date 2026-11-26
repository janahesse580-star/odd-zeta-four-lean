import OddZetaFour.G46.Padic.Stage2B.IsolatedNormalized
import OddZetaFour.G46.Padic.Stage2B.IsolatedBridge
import OddZetaFour.G46.Padic.Stage2B.IsolatedZeros
import OddZetaFour.G46.Padic.Stage2B.IsolatedFold
import OddZetaFour.G46.Padic.Stage2B.WindowFromFolds

/-! Concrete local packets in the isolated singular zones of G46. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem isolated_foldWindow (n : ℕ) [hp : Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (hlo : 8*n < r.val) (hhi : r.val ≤ 16*n)
    (q : Fin 4 → ℚ) (hq : ∀ a, q a ∈ sixGateIntegralRing (windowPrime n)) :
    Nonempty (FoldWindow n q r) := by
  let p := windowPrime n
  let k := center n-r.val
  let t : ℚ := -(p : ℚ)-(k : ℚ)
  let z := zeroMultiplicity n (p-r.val)
  let d := windowHeadMultiplicity n r
  let S := sixGateIntegralRing p
  let κ := normalization n / (p : ℚ)^6
  let D := taylor t (regularDenominator n k)
  have hd : 3 ≤ d ∧ d ≤ 5 := by
    dsimp [d,windowHeadMultiplicity,zoneAt]
    split_ifs <;> simp_all [zoneHead] <;> omega
  have hz : z = 5-d := by
    have hn : 0 < n := by have := window_n_ge hp.out; omega
    dsimp only [z,p,d,windowHeadMultiplicity]
    rw [zone_evalZeroMultiplicity hn (by have := r.isLt; omega)]
    simp only [zoneAt]
    split_ifs <;> simp_all [zoneHead,zoneEvalZeroMultiplicity] <;> omega
  have hrp : r.val ≤ p := by unfold p windowPrime; omega
  have hrc : r.val ≤ center n := by unfold center; omega
  have ht : t = -((center n : ℚ)+(p-r.val : ℕ)) := by
    dsimp [t,k]
    rw [Nat.cast_sub hrp, Nat.cast_sub hrc]
    ring
  have ht' : t+(center n : ℚ) = (windowLift n r : ℚ) := by
    dsimp [t,k,windowLift,p]
    rw [Nat.cast_sub hrc]
    push_cast
    ring
  obtain ⟨P,hPi,hP₀,hPv,hP⟩ := isolated_stripped_numerator n r.val hlo hhi
  rw [← ht] at hP
  have hκ := isolated_normalized_factor_unit n
  let A := C κ*P
  have hAi : PolyInSubring S A :=
    polyInSubring_mul (polyInSubring_C ((sixGateIntegralRing_mem_iff p κ).mpr hκ.2.ge)) hPi
  have hA₀ : A.coeff 0 ≠ 0 := by
    change (C κ*P).coeff 0 ≠ 0
    rw [coeff_C_mul]
    exact mul_ne_zero hκ.1 hP₀
  have hAv : padicValRat p (A.coeff 0) = 0 := by
    change padicValRat p ((C κ*P).coeff 0) = _
    rw [coeff_C_mul,padicValRat.mul hκ.1 hP₀,hκ.2,hPv,add_zero]
  obtain ⟨hk,_⟩ := isolated_window_poles_mem hhi
  obtain ⟨hsep,_⟩ := isolated_window_poles_separated hhi
  have hDi : PolyInSubring S D := by
    rw [show D = taylor (-(p : ℚ)) (taylor (-(k : ℚ)) (regularDenominator n k)) by
      rw [taylor_taylor]; simp [D,t,sub_eq_add_neg]]
    exact polyInSubring_taylor (regularCofactor_integral n p k hk) (S.neg_mem (natCast_mem _ _))
  have hDn : D.coeff 0 ≠ 0 := by
    rw [show D = taylor (-(p : ℚ)) (taylor (-(k : ℚ)) (regularDenominator n k)) by
      rw [taylor_taylor]; simp [D,t,sub_eq_add_neg]]
    apply local_cofactor_const_shift_not_zero n k hk
    intro a ha he
    have hEq : (a : ℤ)-k = (p : ℤ) := by
      apply Rat.intCast_injective
      push_cast
      linarith
    exact hsep a ha (hEq.symm ▸ dvd_refl (p : ℤ))
  have hDv : padicValRat p (D.coeff 0) = 0 := by
    have hv := (sixGateIntegralRing_mem_iff _ _).mp (hDi 0)
    have hI := isolated_cofactor_inv_at_minus_prime n k hk hsep
    rw [taylor_taylor, ← sub_eq_add_neg] at hI
    change (D.coeff 0)⁻¹ ∈ S at hI
    have hv' := (sixGateIntegralRing_mem_iff _ _).mp hI
    rw [padicValRat.inv] at hv'
    omega
  obtain ⟨U,hU,hU₀,hUv,hhead⟩ := isolated_Hasse_head p d hd.1 hd.2 A D hAi hDi hA₀ hAv hDn hDv
  have hcoeff (i j : Fin (fourRank n)) :
      ∃ e : ℚ, e ∈ S ∧ foldedMomentMatrix n q r i j =
        ((foldTaylorColumns n r d)*isolatedHead p d U.coeff*(foldTaylorColumns n r d).transpose) i j +
          (p : ℚ)^6*e := by
    let f : ℚ[X] := X^(2*i.val)
    let g : ℚ[X] := X^(2*j.val)
    have hfi : PolyInSubring S f := polyInSubring_pow polyInSubring_X _
    have hgi : PolyInSubring S g := polyInSubring_pow polyInSubring_X _
    have heven (i : ℕ) : ((X : ℚ[X])^(2*i)).comp (-X) = X^(2*i) := by
      rw [pow_comp,X_comp]
      exact (show Even (2*i) from ⟨i,by omega⟩).neg_pow X
    obtain ⟨e₀,he₀,h₀⟩ := isolated_folded_moment_split n r hhi q hq f g hfi hgi
    rw [ite_eq_left (by omega : 8*n+1 ≤ r.val)] at h₀
    obtain ⟨e₁,he₁,h₁⟩ := isolated_singular_as_Hasse n r.val hhi f g hfi hgi (heven _) (heven _)
    let F := taylor (windowLift n r : ℚ) f
    let G := taylor (windowLift n r : ℚ) g
    have htest : taylor t ((f*g).comp (X+C (center n : ℚ))) = F*G := by
      simp only [F,G,taylor_apply,comp_assoc,add_comp,X_comp,C_comp,mul_comp]
      rw [add_assoc,← C_add,ht']
    have hshift : taylor t (C κ*numerator n*(f*g).comp (X+C (center n : ℚ))) =
        X^(5-d)*(A*(F*G)) := by
      have hz' : zeroMultiplicity n (windowPrime n-r.val) = 5-d := hz
      rw [taylor_mul,taylor_mul,taylor_C,hP,hz',htest]
      simp only [A]
      ring
    have hm : ((foldTaylorColumns n r d)*isolatedHead p d U.coeff*
        (foldTaylorColumns n r d).transpose) i j =
        ∑ a : Fin d, ∑ b : Fin d, F.coeff a.val*isolatedHead p d U.coeff a b*G.coeff b.val := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,foldTaylorColumns,F,G,f,g, Finset.sum_mul]
      rw [Finset.sum_comm]
    refine ⟨e₀+e₁,S.add_mem he₀ he₁,?_⟩
    change foldedMoment n q f g r = _
    rw [h₀, h₁]
    change (p : ℚ)^6 * localQuotient
      (taylor t (C κ*numerator n*(f*g).comp (X+C (center n : ℚ))))
      (((X+C (-(p : ℚ)))^10)*D) 4 + _ + _ = _
    rw [hshift, C_neg, ← sub_eq_add_neg, hhead F G, hm]
    ring
  choose e he hEq using hcoeff
  let E : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ := fun i j => e i j
  obtain ⟨T,hT,hInv⟩ := isolatedHead_rightInverse_integral p d U.coeff hd.2 hU₀ hUv hU
  have hT' : IntegralMatrix p ((p : ℚ)^5 • T) :=
    fun i j => S.mul_mem (S.pow_mem (natCast_mem _ _) _) (hT i j)
  have hInv' : isolatedHead p d U.coeff*((p : ℚ)^5 • T) = (p : ℚ)^5 • 1 := by
    rw [Matrix.mul_smul,hInv]
  refine foldWindow_of_taylor_head n q r (isolatedHead p d U.coeff) ((p : ℚ)^5 • T) E
    1 one_ne_zero (by simp) hT' he hInv' ?_
  ext i j
  let L := foldTaylorColumns n r d * isolatedHead p d U.coeff * (foldTaylorColumns n r d).transpose
  change foldedMomentMatrix n q r i j = ((1 : ℚ) • L + (p : ℚ)^6 • E) i j
  rw [one_smul,Matrix.add_apply]
  change foldedMomentMatrix n q r i j = L i j + (p : ℚ)^6 * e i j
  exact hEq i j

end OddZetaFour.G46.Padic
