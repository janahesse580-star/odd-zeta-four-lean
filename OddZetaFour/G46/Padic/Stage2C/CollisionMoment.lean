import OddZetaFour.G46.Padic.Stage2B.CollisionHarmonic
import OddZetaFour.G46.Padic.Stage2B.UnmatchedTransport
import OddZetaFour.G46.Padic.Stage2C.CollisionEndpointZeta
import OddZetaFour.G46.Padic.Stage2C.RawAssembly

/-! The actual folded G46 moment is the finite collision Laurent coefficient
plus a locally integral multiple of p^6. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Padic

theorem foldedMoment_eq_collisionRawLocalQuotient_add_p6
    (n : ℕ) [Fact (windowPrime n).Prime] (r : FoldedRadius n) (ha : 16*n < r.val)
    (q : Fin 4 → ℚ) (hq : ∀ j, q j ∈ sixGateIntegralRing (windowPrime n))
    (f g : ℚ[X]) (hfe : f.comp (-X) = f) (hge : g.comp (-X) = g)
    (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    ∃ e : ℚ, e ∈ sixGateIntegralRing (windowPrime n) ∧
      foldedMoment n q f g r =
        collisionRawLocalQuotient n r.val q (taylor (windowLift n r : ℚ) f)
          (taylor (windowLift n r : ℚ) g) + (windowPrime n : ℚ)^6*e := by
  let p := windowPrime n
  let c := collisionCaseAt n r.val
  let k := collisionCenterAddress n r.val
  let l := collisionOtherAddress n r.val
  let x := -(k : ℚ)
  let a : ℤ := (r.val : ℤ)-p
  let b : ℤ := r.val
  let A := taylor x (pairTestNumerator n (normalization n/(p : ℚ)^6) f g)
  let D₀ := taylor x (collisionRawDenominator n r.val)
  let D := D₀ * (X-C (p : ℚ))^c.m
  let Q := (X-C (p : ℚ))^5
  let U := collisionUnmatchedRaw p c.dim
  let T := ∑ j : Fin 4, C (q j)*collisionRawZeta p (3+2*j.val)
  let Z := pairedZetaMoment n q f g k + pairedZetaMoment n q f g l
  let F := principalFourthAt n f g k
  let G := principalFourthAt n f g l
  let M := ∑ u ∈ Ioo a b, -2*F u
  let K := localQuotient A D (c.q+4) + localQuotient A (D*Q) (c.q-1)
  obtain ⟨y,hy,hfold⟩ := actual_collision_fold_harmonic_split n r ha q f g hfe hge hf hg
  change foldedMoment n q f g r = Z+(M+G a-F b)+(p : ℚ)^6*y at hfold
  obtain ⟨e,he,hends⟩ := actual_collision_endpoints_local n r ha f g hf hg
  change G a-F b = (p : ℚ)^6*(K+e) at hends
  obtain ⟨z,hz,hzeta⟩ := actual_collision_zeta_local n r ha q hq f g hf hg
  change Z = (p : ℚ)^6 * (localQuotient (A*T) D (c.q-1)+z) at hzeta
  have hmid : M = (p : ℚ)^6 * localQuotient (A*U) D (c.q-1) :=
    actual_collision_unmatched_local n r ha f g
  have hraw := collisionRawLocalQuotient_eq_four_terms n r ha q f g
  change collisionRawLocalQuotient n r.val q (taylor (windowLift n r : ℚ) f)
    (taylor (windowLift n r : ℚ) g) = (p : ℚ)^6 *
      (K+localQuotient (A*U) D (c.q-1)+localQuotient (A*T) D (c.q-1)) at hraw
  refine ⟨z+e+y, (sixGateIntegralRing p).add_mem ((sixGateIntegralRing p).add_mem hz he) hy, ?_⟩
  rw [hfold,hraw]
  linear_combination hzeta + hmid + hends

end OddZetaFour.G46.Padic
