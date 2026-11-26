import OddZetaFour.G46.Padic.Stage2B.CollisionGeometry
import OddZetaFour.G46.Padic.Stage2B.IsolatedJets
import OddZetaFour.G46.Padic.Stage2B.WindowFromFolds

/-! Turning the scaled collision coefficient into a selected matrix block. -/

noncomputable section
set_option autoImplicit false

namespace OddZetaFour.G46.Padic

open Finset Polynomial Matrix OddZetaSix
open scoped Polynomial Matrix

theorem collisionHead_jet_coefficient (p : ℕ) (c : CollisionCase) (A F G : ℚ[X])
    (hp : (p : ℚ) ≠ 0) :
    (∑ i : Fin c.dim, ∑ j : Fin c.dim, F.coeff i.val * localHead p c A.coeff i j * G.coeff j.val) =
      (p : ℚ)^c.base *
        (dilateJet p F * (dilateJet p G * A)).coeff (c.dim-1) := by
  have hd : 0 < c.dim := by cases c <;> decide
  rw [coeff_triple_mul_within hd, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [localHead_apply p c A.coeff i j hp]
  by_cases hij : i.val+j.val < c.dim
  · rw [ite_eq_left hij, ite_eq_left hij, dilateJet_coeff, dilateJet_coeff,
      zpow_add₀ hp, zpow_add₀ hp, zpow_natCast, zpow_natCast]
    ring
  · simp [hij]

/-- The full collision models have locally integral scaled inverses whenever
none of their entries is the exceptional last corner in the (6,6) case. -/
theorem collisionFullHead_scaledInverse {n r : ℕ} [hp : Fact (windowPrime n).Prime]
    (hr : r ≤ 39*n/2) (ha : 16*n < r)
    (hc : collisionCaseAt n r ≠ .c66) (q : Fin 4 → ℚ)
    (hq : ∀ j, q j ∈ sixGateIntegralRing (windowPrime n)) :
    let c := collisionCaseAt n r
    let p := windowPrime n
    ∃ T : Matrix (Fin c.dim) (Fin c.dim) ℚ,
      IntegralMatrix p T ∧ localHead p c (concreteCollisionHeadJet n r q).coeff * T =
        (p : ℚ)^5 • 1 := by
  let c := collisionCaseAt n r
  let p := windowPrime n
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨g,v,w,hTrunc,hExpansion,hv,hw,_⟩ := concreteCollisionHeadJet_inverse hr ha q hq
  refine ⟨(p : ℚ)^5 • localInverse p c g, ?_, ?_⟩
  · intro i j
    exact localInverse_smul_integral p c g v w hExpansion hv hw i j (fun h => hc h.1)
  · rw [Matrix.mul_smul, localHead_mul_inverse p c _ g hp0 hTrunc]

/-- Construct a selected block in any of the three full collision zones from
the radius's coefficient identity and its locally integral remainder. -/
theorem foldWindow_of_full_collision_formula (n : ℕ) (q : Fin 4 → ℚ)
    [hp : Fact (windowPrime n).Prime] (r : FoldedRadius n) (ha : 16*n < r.val)
    (hc : collisionCaseAt n r.val ≠ .c66)
    (hq : ∀ j, q j ∈ sixGateIntegralRing (windowPrime n))
    (hm : ∀ i j : Fin (fourRank n),
      ∃ b : ℚ, b ∈ sixGateIntegralRing (windowPrime n) ∧
        foldedMomentMatrix n q r i j =
          collisionUnit n r.val * ((windowPrime n : ℚ)^(collisionCaseAt n r.val).base *
            (dilateJet (windowPrime n) (taylor (windowLift n r : ℚ) (X^(2*i.val))) *
              (dilateJet (windowPrime n) (taylor (windowLift n r : ℚ) (X^(2*j.val))) *
                concreteCollisionHeadJet n r.val q)).coeff ((collisionCaseAt n r.val).dim-1))
          + (windowPrime n : ℚ)^6*b) :
    Nonempty (FoldWindow n q r) := by
  classical
  let p := windowPrime n
  let c := collisionCaseAt n r.val
  let d := windowHeadMultiplicity n r
  have hr : r.val ≤ 39*n/2 := by have := r.isLt; omega
  have hdim : d = c.dim := collisionCaseAt_head ha hc
  let e : Fin d ≃ Fin c.dim := finCongr hdim
  let re := Matrix.reindexAlgEquiv ℚ ℚ e.symm
  let A := concreteCollisionHeadJet n r.val q
  let D₀ := localHead p c A.coeff
  obtain ⟨T₀,hT₀,hDT₀⟩ := collisionFullHead_scaledInverse hr ha hc q hq
  let D := re D₀
  let T := re T₀
  have hDT : D*T = (p : ℚ)^5 • 1 := by
    change re D₀ * re T₀ = _
    rw [← map_mul, hDT₀, map_smul, map_one]
  have hT : IntegralMatrix p T := fun i j => hT₀ (e i) (e j)
  choose B hB hM using hm
  let R : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ := fun i j => B i j
  have hR : IntegralMatrix p R := hB
  obtain ⟨hη,hηv⟩ := collisionUnit_properties hr ha
  apply foldWindow_of_taylor_head n q r D T R (collisionUnit n r.val) hη hηv hT hR hDT
  let Y := foldTaylorColumns n r d
  change foldedMomentMatrix n q r =
    collisionUnit n r.val • (Y*D*Y.transpose) + (p : ℚ)^6 • R
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hM]
  have hx := collisionHead_jet_coefficient p c A
    (taylor (windowLift n r : ℚ) (X^(2*i.val)))
    (taylor (windowLift n r : ℚ) (X^(2*j.val)))
      (by exact_mod_cast hp.out.ne_zero)
  rw [← hx]
  congr 2
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv e.symm _ _ (fun a => ?_)
  refine Fintype.sum_equiv e.symm _ _ (fun b => ?_)
  have hval (z : Fin c.dim) : (e.symm z).val = z.val := by simp [e, finCongr]
  simp [Y, D, re, foldTaylorColumns, hval, D₀, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]

end OddZetaFour.G46.Padic
