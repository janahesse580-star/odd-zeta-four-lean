import OddZetaFour.G46.Padic.Stage2B.Isolated
import OddZetaFour.G46.Padic.Stage2B.FoldedMoments

/-! Applying the separated-pole split to the folded G46 matrix entries. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem pairedPoleMoment_eq_contributions (n k : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X]) :
    pairedPoleMoment n q f g k = isolatedPoleContribution n k q f g +
      isolatedPoleContribution n (kernelReflectedPole n k) q f g := by
  have horder : poleOrder n (kernelReflectedPole n k) = poleOrder n k := by
    simpa only [kernelPoleOrder_eq_poleOrder] using kernel_pole_order_reflection n k
  simp only [pairedPoleMoment, isolatedPoleContribution, horder, map_sum, map_add,
    Finset.sum_add_distrib]

theorem isolated_folded_moment_split (n : ℕ) [hp : Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (hr : r.val ≤ 16*n) (q : Fin 4 → ℚ)
    (hq : ∀ a, q a ∈ sixGateIntegralRing (windowPrime n))
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    ∃ e : ℚ, e ∈ sixGateIntegralRing (windowPrime n) ∧
      foldedMoment n q f g r =
        (if 8*n+1 ≤ r.val then isolatedSingularMoment (windowPrime n) n (center n+r.val) f g
         else 0) + (windowPrime n : ℚ)^6*e := by
  have hreflect : kernelReflectedPole n (center n-r.val) = center n+r.val := by
    unfold kernelReflectedPole center
    omega
  by_cases h0 : r.val = 0
  · have hreflect₀ : kernelReflectedPole n (center n) = center n := by
      simpa [h0] using hreflect
    have hfold : foldedMoment n q f g r = isolatedPoleContribution n (center n) q f g := by
      rw [foldedMoment_center n q f g r h0, pairedPoleMoment_eq_contributions, hreflect₀]
      ring
    have hsep := (isolated_window_poles_separated (show 0 ≤ 16*n by omega)).1
    have hk := (isolated_window_poles_mem (show 0 ≤ 16*n by omega)).1
    rw [Nat.sub_zero] at hsep hk
    have hcut := local_harmonic_p_gt n 0
    rw [Nat.sub_zero] at hcut
    obtain ⟨e,he,hr⟩ := isolated_pole_contribution_split n (center n) q hq f g hf hg hk hsep
      (by have := hp.out.pos; omega)
    rw [ite_eq_right (not_le_of_gt hcut), zero_add] at hr
    exact ⟨e, he, by simpa [hfold,h0] using hr⟩
  · rw [foldedMoment_isolated n q f g r (by omega) hr, pairedPoleMoment_eq_contributions, hreflect]
    exact isolated_window_pair_split hr q hq f g hf hg

/-- In the regular zone, including the reflection fixed point, every
p-integral specialization of all five affine coordinates lies in p^6 S. -/
theorem regular_folded_moment_prime_pow_six (n : ℕ) [Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (hr : r.val ≤ 8*n) (q : Fin 4 → ℚ)
    (hq : ∀ a, q a ∈ sixGateIntegralRing (windowPrime n))
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    ∃ e : ℚ, e ∈ sixGateIntegralRing (windowPrime n) ∧
      foldedMoment n q f g r = (windowPrime n : ℚ)^6*e := by
  obtain ⟨e,he,h⟩ := isolated_folded_moment_split n r (by omega) q hq f g hf hg
  exact ⟨e,he,by simpa only [ite_eq_right (by omega : ¬8*n+1 ≤ r.val), zero_add] using h⟩

end OddZetaFour.G46.Padic
