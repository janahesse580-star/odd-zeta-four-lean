import OddZetaFour.G46.Padic.Stage2B.CollisionFarNumerator
import OddZetaFour.G46.Padic.Stage2B.Perturbation
import OddZetaFour.G46.Padic.Stage2B.ConcretePair
import OddZetaFour.G46.Padic.Stage2B.AliasSeparation

/-! Concrete collision orders, far factors, and local unit of the frozen kernel. -/

noncomputable section
set_option autoImplicit false

namespace OddZetaFour.G46.Padic

open Finset Polynomial OddZetaSix
open scoped Polynomial

def collisionCaseAt (n r : ℕ) : CollisionCase :=
  if r ≤ 17*n then .c94 else
  if r ≤ 18*n then .c84 else
  if r ≤ 19*n then .c75 else .c66

def collisionCenterAddress (n r : ℕ) : ℕ :=
  center n+(windowPrime n-r)

def collisionOtherAddress (n r : ℕ) : ℕ :=
  center n-r

theorem collisionAddresses_difference {n r : ℕ} (hr : r ≤ 39*n/2) :
    collisionCenterAddress n r = collisionOtherAddress n r + windowPrime n := by
  unfold collisionCenterAddress collisionOtherAddress center windowPrime
  omega

theorem collisionTaylor_centered_tests {n r : ℕ} (hr : r ≤ 39*n/2) (f g : ℚ[X]) :
    taylor (-(collisionCenterAddress n r : ℚ)) ((f*g).comp (X+C (center n : ℚ))) =
      taylor ((r : ℚ)-(windowPrime n : ℚ)) f * taylor ((r : ℚ)-(windowPrime n : ℚ)) g := by
  have hrp : r ≤ windowPrime n := by unfold windowPrime; omega
  have hcenter : -(collisionCenterAddress n r : ℚ)+(center n : ℚ) =
      (r : ℚ)-(windowPrime n : ℚ) := by
    unfold collisionCenterAddress
    push_cast [Nat.cast_sub hrp]
    ring
  rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, add_assoc, ← C_add,
    hcenter, ← taylor_apply, taylor_mul]

theorem collisionCaseAt_orders {n r : ℕ} (hr : r ≤ 39*n/2) (ha : 16*n < r) :
    poleOrder n (collisionCenterAddress n r) = (collisionCaseAt n r).q ∧
      poleOrder n (collisionOtherAddress n r) = (collisionCaseAt n r).m := by
  have h := zone_poleOrders hr
  have h₈ : ¬ r ≤ 8*n := by omega
  have h₉ : ¬ r ≤ 9*n := by omega
  have h₁₀ : ¬ r ≤ 10*n := by omega
  have h₁₆ : ¬ r ≤ 16*n := by omega
  simp only [zoneAt, ite_eq_right h₈, ite_eq_right h₉, ite_eq_right h₁₀, ite_eq_right h₁₆] at h
  simp only [collisionCaseAt, collisionCenterAddress, collisionOtherAddress]
  split_ifs at h ⊢ <;>
    simp_all [zonePoleMultiplicity, CollisionCase.q, CollisionCase.m, Prod.mk.injEq]

theorem collisionCaseAt_head {n r : ℕ} (ha : 16*n < r)
    (hcase : collisionCaseAt n r ≠ .c66) :
    zoneHead (zoneAt n r) = (collisionCaseAt n r).dim := by
  have h₈ : ¬ r ≤ 8*n := by omega
  have h₉ : ¬ r ≤ 9*n := by omega
  have h₁₀ : ¬ r ≤ 10*n := by omega
  have h₁₆ : ¬ r ≤ 16*n := by omega
  simp only [collisionCaseAt] at hcase
  simp only [zoneAt, ite_eq_right h₈, ite_eq_right h₉, ite_eq_right h₁₀, ite_eq_right h₁₆,
    collisionCaseAt]
  split_ifs at hcase ⊢ <;> simp_all [zoneHead, CollisionCase.dim, CollisionCase.q]

private theorem collisionFarSeparation {n r : ℕ} (hr : r ≤ 39*n/2)
    (ha : 16*n < r) :
    ∀ t ∈ ((kernelPoleSet n).erase (collisionCenterAddress n r)).erase
      (collisionOtherAddress n r),
      ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-(collisionCenterAddress n r : ℕ) := by
  intro t ht
  obtain ⟨hother,ht'⟩ := mem_erase.mp ht
  obtain ⟨hcenter,ht''⟩ := mem_erase.mp ht'
  exact (collisionPole_far_noncongruent hr ha ht'' hother hcenter).2

/-- The unnormalized far polynomial with the near roots omitted. -/
def collisionRawDenominator (n r : ℕ) : ℚ[X] :=
  pairFarFactor n (collisionCenterAddress n r) (collisionOtherAddress n r)

theorem collisionRawDenominator_integral (n r : ℕ) (S : Subring ℚ) :
    PolyInSubring S (collisionRawDenominator n r) := by
  unfold collisionRawDenominator pairFarFactor pairPoleFactor
  apply polyInSubring_prod
  intro t _
  exact polyInSubring_pow (polyInSubring_add polyInSubring_X
    (polyInSubring_C (natCast_mem S _))) _

theorem collisionRawDenominator_eval_unit {n r : ℕ}
    [Fact (windowPrime n).Prime] (hr : r ≤ 39*n/2) (ha : 16*n < r) :
    let a := -(collisionCenterAddress n r : ℚ)
    (collisionRawDenominator n r).eval a ≠ 0 ∧
      padicValRat (windowPrime n) ((collisionRawDenominator n r).eval a) = 0 := by
  refine ⟨pair_far_eval_ne_zero _ _ _, ?_⟩
  exact pairFarFactor_eval_val _ _ _ _ (collisionFarSeparation hr ha)

def collisionFarDenominator (n r : ℕ) : ℚ[X] :=
  normalizeJetFactor (taylor (-(collisionCenterAddress n r : ℚ)) (collisionRawDenominator n r))

theorem collisionFarDenominator_properties {n r : ℕ} [Fact (windowPrime n).Prime]
    (hr : r ≤ 39*n/2) (ha : 16*n < r) :
    PolyInSubring (sixGateIntegralRing (windowPrime n)) (collisionFarDenominator n r) ∧
      (collisionFarDenominator n r).coeff 0 = 1 := by
  let a := -(collisionCenterAddress n r : ℚ)
  let P := taylor a (collisionRawDenominator n r)
  obtain ⟨h0,hv⟩ := collisionRawDenominator_eval_unit hr ha
  have hcoeff : P.coeff 0 = (collisionRawDenominator n r).eval a := by
    simp [P, taylor_coeff_zero]
  have hP : P.coeff 0 ≠ 0 := by rw [hcoeff]; exact h0
  change PolyInSubring _ (normalizeJetFactor P) ∧ (normalizeJetFactor P).coeff 0 = 1
  refine ⟨normalizeJetFactor_integral _ (polyInSubring_taylor (collisionRawDenominator_integral n r _)
    ((sixGateIntegralRing (windowPrime n)).neg_mem (natCast_mem _ _))) hP ?_,
    normalizeJetFactor_zero hP⟩
  rw [hcoeff]
  exact hv

/-- What remains of the kernel normalization after the scalar `p^6` and the
constant terms of the near-root cofactor have been removed. -/
def collisionUnit (n r : ℕ) : ℚ :=
  let a := -(collisionCenterAddress n r : ℚ)
  normalization n / (windowPrime n : ℚ)^6 *
    ((numerator n).eval a / (collisionRawDenominator n r).eval a)

theorem collisionUnit_properties {n r : ℕ} [hp : Fact (windowPrime n).Prime]
    (hr : r ≤ 39*n/2) (ha : 16*n < r) :
    collisionUnit n r ≠ 0 ∧ padicValRat (windowPrime n) (collisionUnit n r) = 0 := by
  let p := windowPrime n
  let a := -(collisionCenterAddress n r : ℚ)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hκ := kernelNormalization_ne_zero n
  obtain ⟨hn0,hnv⟩ := collisionFarNumerator_eval_unit hr ha
  obtain ⟨hd0,hdv⟩ := collisionRawDenominator_eval_unit hr ha
  change (numerator n).eval a ≠ 0 at hn0
  change padicValRat p ((numerator n).eval a) = 0 at hnv
  change (collisionRawDenominator n r).eval a ≠ 0 at hd0
  change padicValRat p ((collisionRawDenominator n r).eval a) = 0 at hdv
  have hA := div_ne_zero hκ (pow_ne_zero 6 hp0)
  have hB := div_ne_zero hn0 hd0
  refine ⟨mul_ne_zero hA hB, ?_⟩
  change padicValRat p (normalization n/(p : ℚ)^6 *
    ((numerator n).eval a / (collisionRawDenominator n r).eval a)) = 0
  rw [padicValRat.mul hA hB, padicValRat.div hκ (pow_ne_zero 6 hp0),
    normalization_val hp.out, padicValRat.pow, padicValRat.self hp.out.one_lt,
    padicValRat.div hn0 hd0, hnv, hdv]
  norm_num

/-- The coefficients of the collision model belonging to the actual radius. -/
def concreteCollisionHeadJet (n r : ℕ) (q : Fin 4 → ℚ) : ℚ[X] :=
  let c := collisionCaseAt n r
  collisionHeadJet (windowPrime n) c (collisionFarNumerator n r) (collisionFarDenominator n r)
    (collisionCorrection (windowPrime n) c.dim q)

theorem concreteCollisionHeadJet_inverse {n r : ℕ} [hp : Fact (windowPrime n).Prime]
    (hr : r ≤ 39*n/2) (ha : 16*n < r) (q : Fin 4 → ℚ)
    (hq : ∀ j, q j ∈ sixGateIntegralRing (windowPrime n)) :
    let c := collisionCaseAt n r
    let p := windowPrime n
    ∃ g v w : ℕ → ℚ,
      TruncatedInverse c.dim (concreteCollisionHeadJet n r q).coeff g ∧
      ReciprocalExpansion p c g v w ∧ (∀ j : ℕ, AtLeast p (j : ℤ) (v j)) ∧
      (∀ j : ℕ, w j ∈ sixGateIntegralRing p) ∧ v 0 = 1 := by
  obtain ⟨hN,hN0⟩ := collisionFarNumerator_properties hr ha
  obtain ⟨hD,hD0⟩ := collisionFarDenominator_properties hr ha
  exact normalizedCollisionJet_fourSlots _ _ hN hD hN0 hD0 q hq (windowPrime_ge hp.out)

end OddZetaFour.G46.Padic
