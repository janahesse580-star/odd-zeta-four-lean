import OddZetaFour.G46.Padic.Stage2B.CollisionHarmonic
import OddZetaFour.G46.Padic.Stage2B.CollisionZeta
import OddZetaFour.G46.Padic.Stage2B.CollisionRawReduction
import OddZetaFour.G46.Padic.Stage2B.PairRawTransport
import OddZetaFour.G46.Padic.Stage2B.PairEndpoints

/-! Transport the genuine resonant endpoints and four zeta slots to the
shifted numerator and denominators of the collision quotient. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

def collisionNormalizedTaylorNumerator (n r : ℕ) (f g : ℚ[X]) : ℚ[X] :=
  taylor (-(collisionCenterAddress n r : ℚ))
    (pairTestNumerator n (normalization n / (windowPrime n : ℚ)^6) f g)

theorem collisionNormalizedTaylorNumerator_eq {n r : ℕ} (hr : r ≤ 39*n/2) (f g : ℚ[X]) :
    collisionNormalizedTaylorNumerator n r f g =
      C (normalization n / (windowPrime n : ℚ)^6) *
        (taylor (-(collisionCenterAddress n r : ℚ)) (numerator n) *
          taylor ((r : ℚ) - (windowPrime n : ℚ)) f *
          taylor ((r : ℚ) - (windowPrime n : ℚ)) g) := by
  rw [collisionNormalizedTaylorNumerator,pairTestNumerator,taylor_mul,taylor_mul,taylor_C,
    collisionTaylor_centered_tests hr]
  ring

def collisionShiftedDenominator (n r : ℕ) : ℚ[X] :=
  taylor (-(collisionCenterAddress n r : ℚ)) (collisionRawDenominator n r) *
    (X-C (windowPrime n : ℚ))^(collisionCaseAt n r).m

def collisionZetaPolynomial (p : ℕ) (q : Fin 4 → ℚ) : ℚ[X] :=
  ∑ j : Fin 4, C (q j) * collisionRawZeta p (3+2*j.val)

private theorem collision_pair_data {n r : ℕ} (hr : r ≤ 39*n/2) (ha : 16*n < r) :
    let k := collisionCenterAddress n r
    let l := collisionOtherAddress n r
    k ∈ kernelPoleSet n ∧ l ∈ kernelPoleSet n ∧ k ≠ l ∧
      (∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-k) ∧
      (∀ t ∈ ((kernelPoleSet n).erase l).erase k, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-l) := by
  obtain ⟨hl,hk⟩ := collisionPole_addresses hr ha
  have hdiff := collisionAddresses_difference hr
  have hp : 0 < windowPrime n := by simp [windowPrime]
  refine ⟨hk,hl,by omega,?_,?_⟩
  · intro t ht
    obtain ⟨htl,ht'⟩ := mem_erase.mp ht
    obtain ⟨htk,ht''⟩ := mem_erase.mp ht'
    exact (collisionPole_far_noncongruent hr ha ht'' htl htk).2
  · intro t ht
    obtain ⟨htk,ht'⟩ := mem_erase.mp ht
    obtain ⟨htl,ht''⟩ := mem_erase.mp ht'
    exact (collisionPole_far_noncongruent hr ha ht'' htl htk).1

theorem collision_near_shift {n r : ℕ} (hr : r ≤ 39*n/2) :
    taylor (-(collisionCenterAddress n r : ℚ)) (X-C (-(collisionOtherAddress n r : ℚ))) =
      X - C (windowPrime n : ℚ) := by
  have hxy : -(collisionCenterAddress n r : ℚ) - -(collisionOtherAddress n r : ℚ) =
      -(windowPrime n : ℚ) := by
    rw [collisionAddresses_difference hr, Nat.cast_add]
    ring
  rw [taylor_sub_at,hxy,C_neg,sub_eq_add_neg]

theorem principalFourthAt_pair_scaled (n k l : ℕ) [Fact (windowPrime n).Prime]
    (hk : k ∈ kernelPoleSet n) (hl : l ∈ kernelPoleSet n) (hne : k ≠ l)
    (u : ℤ) (f g : ℚ[X]) :
    let p := windowPrime n
    let A := pairTestNumerator n (normalization n/(p : ℚ)^6) f g
    principalFourthAt n f g k u = (p : ℚ)^6 *
      principalHasseFour ((u : ℚ)-center n) (-(k : ℚ)) (poleOrder n k)
        (pairLaurentCoeff A (pairFarFactor n k l) (-(k : ℚ)) (-(l : ℚ))
          (poleOrder n k) (poleOrder n l)) := by
  intro p A
  rw [principalFourthAt_eq_Hasse]
  simp only [principalHasseFour, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val+1 ≤ poleOrder n k := by have := i.isLt; omega
  have hIdx : poleOrder n k-(i.val+1) = poleOrder n k-1-i.val := by omega
  have hs := frozen_slot_scaled n k l (i.val+1) hk hl hne (by omega) f g
  have hSlot : localPrincipal n k (i.val+1) f g = (p : ℚ)^6 *
      pairLaurentCoeff A (pairFarFactor n k l) (-(k : ℚ)) (-(l : ℚ))
        (poleOrder n k) (poleOrder n l) i := by
    simpa only [ite_eq_left hi,pairSlot,pairLaurentCoeff,hIdx,p,A] using hs
  rw [hSlot]
  ring

theorem actual_collision_endpoints_local (n : ℕ) [Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (ha : 16*n < r.val) (f g : ℚ[X])
    (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    let p := windowPrime n
    let a : ℤ := (r.val : ℤ)-p
    let b : ℤ := r.val
    let k := collisionCenterAddress n r.val
    let l := collisionOtherAddress n r.val
    let c := collisionCaseAt n r.val
    let A := collisionNormalizedTaylorNumerator n r.val f g
    let D := collisionShiftedDenominator n r.val
    let Q : ℚ[X] := (X-C (p : ℚ))^5
    ∃ e : ℚ, e ∈ sixGateIntegralRing p ∧
      principalFourthAt n f g l a - principalFourthAt n f g k b = (p : ℚ)^6 *
        (localQuotient A D (c.q+4) + localQuotient A (D*Q) (c.q-1) + e) := by
  intro p a b k l c A D Q
  have hr : r.val ≤ 39*n/2 := by have := r.isLt; omega
  obtain ⟨hk,hl,hne,hka,hkb⟩ := collision_pair_data hr ha
  obtain ⟨hko,hlo⟩ := collisionCaseAt_orders hr ha
  let T := pairTestNumerator n (normalization n/(p : ℚ)^6) f g
  let S := sixGateIntegralRing p
  have hT : PolyInSubring S T := pairTestNumerator_integral n S _ f g
    (normalization_div_window_prime_pow_six_mem n) hf hg
  obtain ⟨z,hz,he⟩ := collision_endpoint_transfer n k l hk hl hne hka hkb T hT
  have hrp : r.val ≤ windowPrime n := by unfold windowPrime; omega
  have hrc : r.val ≤ center n := by unfold center; omega
  have hxa : (a : ℚ)-center n = -(k : ℚ) := by
    dsimp [a,k,collisionCenterAddress]
    push_cast [Nat.cast_sub hrp]
    ring
  have hxb : (b : ℚ)-center n = -(l : ℚ) := by
    dsimp [b,l,collisionOtherAddress]
    push_cast [Nat.cast_sub hrc]
    ring
  have hD (m : ℕ) : taylor (-(k : ℚ)) (pairFarFactor n k l * (X-C (-(l : ℚ)))^m) =
      taylor (-(k : ℚ)) (collisionRawDenominator n r.val) * (X-C (p : ℚ))^m := by
    rw [taylor_mul,taylor_pow,collision_near_shift hr] <;> rfl
  have hE₁ : pairResidueAt T (pairFarFactor n k l) (-(k : ℚ)) (-(l : ℚ))
      (poleOrder n k+5) (poleOrder n l) = localQuotient A D (c.q+4) := by
    rw [pairResidueAt,hD,hko,hlo,show c.q+5-1=c.q+4 by omega] <;> rfl
  have hE₂ : pairResidueAt T (pairFarFactor n k l) (-(k : ℚ)) (-(l : ℚ))
      (poleOrder n k) (poleOrder n l+5) = localQuotient A (D*Q) (c.q-1) := by
    rw [pairResidueAt,hD,hko,hlo,pow_add]
    change localQuotient A _ (c.q-1) = _
    rw [← mul_assoc] <;> rfl
  refine ⟨-z,S.neg_mem hz,?_⟩
  rw [principalFourthAt_pair_scaled n l k hl hk hne.symm,principalFourthAt_pair_scaled n k l hk hl hne,
    hxa,hxb,pairFarFactor_comm n l k,← mul_sub]
  change (p : ℚ)^6 * _ = _
  rw [he,hE₁,hE₂] <;> ring

theorem actual_collision_zeta_local (n : ℕ) [Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (ha : 16*n < r.val) (q : Fin 4 → ℚ)
    (hq : ∀ j, q j ∈ sixGateIntegralRing (windowPrime n)) (f g : ℚ[X])
    (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    let p := windowPrime n
    let k := collisionCenterAddress n r.val
    let l := collisionOtherAddress n r.val
    let c := collisionCaseAt n r.val
    let A := collisionNormalizedTaylorNumerator n r.val f g
    let D := collisionShiftedDenominator n r.val
    ∃ e : ℚ, e ∈ sixGateIntegralRing p ∧
      pairedZetaMoment n q f g k + pairedZetaMoment n q f g l = (p : ℚ)^6 *
        (localQuotient (A*collisionZetaPolynomial p q) D (c.q-1)+e) := by
  intro p k l c A D
  have hr : r.val ≤ 39*n/2 := by have := r.isLt; omega
  obtain ⟨hk,hl,hne,hka,hkb⟩ := collision_pair_data hr ha
  obtain ⟨hko,hlo⟩ := collisionCaseAt_orders hr ha
  let T := pairTestNumerator n (normalization n/(p : ℚ)^6) f g
  obtain ⟨z,hz,he⟩ := actual_collision_zeta_sum n k l hk hl hne hka hkb q hq f g hf hg
  refine ⟨z,hz,?_⟩
  have hD : taylor (-(k : ℚ)) (pairFarFactor n k l * (X-C (-(l : ℚ)))^poleOrder n l) = D := by
    rw [taylor_mul,taylor_pow,collision_near_shift hr,hlo] <;> rfl
  have hZ :
      (∑ j : Fin 4, let m := 3+2*j.val
        (2*((m+3).choose 4 : ℚ)*q j) *
          pairResidueAt (((X-C (-(k : ℚ)))^(m-1)-(X-C (-(l : ℚ)))^(m-1))*T)
            (pairFarFactor n k l) (-(k : ℚ)) (-(l : ℚ)) (poleOrder n k) (poleOrder n l)) =
        localQuotient (A*collisionZetaPolynomial p q) D (c.q-1) := by
    rw [collisionZetaPolynomial,Finset.mul_sum,localQuotient_sum]
    apply Finset.sum_congr rfl
    intro j _
    let m := 3+2*j.val
    let W := (((X-C (-(k : ℚ)))^(m-1)-(X-C (-(l : ℚ)))^(m-1))*T)
    have hNum : A*(C (q j)*collisionRawZeta p m) =
        C (2*((m+3).choose 4 : ℚ)*q j)*taylor (-(k : ℚ)) W := by
      dsimp only [W]
      rw [collisionRawZeta,taylor_mul,map_sub,taylor_pow,taylor_pow,taylor_at_sub_linear,
        collision_near_shift hr]
      have hA : taylor (-(k : ℚ)) T = A := rfl
      rw [hA]
      simp only [C_mul]
      ring
    change (2*((m+3).choose 4 : ℚ)*q j) *
        localQuotient (taylor (-(k : ℚ)) W)
          (taylor (-(k : ℚ)) (pairFarFactor n k l * (X-C (-(l : ℚ)))^poleOrder n l))
          (poleOrder n k-1) = localQuotient (A*(C (q j)*collisionRawZeta p m)) D (c.q-1)
    rw [hNum,localQuotient_C_mul,hD,hko]
  rw [he,hZ]

theorem collision_endpoint_zeta_shifted (n : ℕ) [Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (ha : 16*n < r.val) (q : Fin 4 → ℚ)
    (hq : ∀ j, q j ∈ sixGateIntegralRing (windowPrime n)) (f g : ℚ[X])
    (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    let p := windowPrime n
    let a : ℤ := (r.val : ℤ)-p
    let b : ℤ := r.val
    let k := collisionCenterAddress n r.val
    let l := collisionOtherAddress n r.val
    let c := collisionCaseAt n r.val
    let A := collisionNormalizedTaylorNumerator n r.val f g
    let D := collisionShiftedDenominator n r.val
    let Q : ℚ[X] := (X-C (p : ℚ))^5
    let T := collisionZetaPolynomial p q
    ∃ e : ℚ, e ∈ sixGateIntegralRing p ∧
      pairedZetaMoment n q f g k + pairedZetaMoment n q f g l +
        principalFourthAt n f g l a - principalFourthAt n f g k b = (p : ℚ)^6 *
        (localQuotient A D (c.q+4) + localQuotient A (D*Q) (c.q-1) +
          localQuotient (A*T) D (c.q-1) + e) := by
  intro p a b k l c A D Q T
  obtain ⟨e,he,hE⟩ := actual_collision_endpoints_local n r ha f g hf hg
  obtain ⟨z,hz,hZ⟩ := actual_collision_zeta_local n r ha q hq f g hf hg
  refine ⟨e+z,(sixGateIntegralRing p).add_mem he hz,?_⟩
  rw [add_sub_assoc,hE,hZ]
  ring

end OddZetaFour.G46.Padic
