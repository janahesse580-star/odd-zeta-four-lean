import OddZetaFour.G46.Padic.HermiteModP
import OddZetaFour.G46.Padic.Zones
import OddZetaFour.G46.Padic.MatrixPerturbation

/-! The G46 seven selected jet flags over the folded interval. -/

noncomputable section
open OddZetaSix

namespace OddZetaFour.G46.Padic

abbrev FoldedRadius (n : ℕ) := Fin (39*n/2+1)

def windowHeadMultiplicity (n : ℕ) (r : FoldedRadius n) : ℕ := zoneHead (zoneAt n r.val)

theorem windowHeadMultiplicity_sum (n : ℕ) (hp : (windowPrime n).Prime) :
    ∑ r : FoldedRadius n, windowHeadMultiplicity n r = fourRank n := by
  change (∑ r : Fin (39*n/2+1), (fun r : ℕ => zoneHead (zoneAt n r)) r.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => zoneHead (zoneAt n r)) (39*n/2+1),
    Nat.range_succ_eq_Icc_zero]
  exact windowHead_sum hp

/-- The concrete selected G46 jets at any integral lifts of their folded nodes.
This allows using the singular pole itself, which may be a negative lift. -/
theorem windowMonomialJets_det_unit (n : ℕ) [hp : Fact (windowPrime n).Prime]
    (x : FoldedRadius n → ℚ) (hx : ∀ r, x r ∈ sixGateIntegralRing (windowPrime n))
    (hxmod : ∀ r, (x r : ZMod (windowPrime n)) = (r.val : ZMod (windowPrime n))) :
    let Y := varyingMonomialJets x (windowHeadMultiplicity n) (windowHeadMultiplicity_sum n hp.out)
    Y.det ≠ 0 ∧ padicValRat (windowPrime n) Y.det = 0 := by
  have hl : (windowPrime n - 1) / 2 = 39*n/2 := by simp [windowPrime]
  refine varyingMonomialJets_det_unit _ x _ _ (by unfold fourRank; have := window_n_ge hp.out; omega)
    hx ?_ ?_
  · intro r s h
    change (x r : ZMod (windowPrime n))^2 = (x s : ZMod (windowPrime n))^2 at h
    rw [hxmod r, hxmod s] at h
    let r' : Fin ((windowPrime n - 1) / 2 + 1) := ⟨r.val, by simpa only [hl] using r.isLt⟩
    let s' : Fin ((windowPrime n - 1) / 2 + 1) := ⟨s.val, by simpa only [hl] using s.isLt⟩
    have he : r' = s' := foldedSquares_injective _ h
    exact Fin.ext (congrArg Fin.val he)
  · intro r hr
    have hr0 : 0 < r.val := by
      by_contra! hz
      have h0 : r.val = 0 := by omega
      simp [windowHeadMultiplicity, h0, zoneAt, zoneHead] at hr
    rw [hxmod]
    exact double_foldedNode_ne_zero _ _ hr0 (by rw [hl]; have := r.isLt; omega)

/-- A congruent integral shear of the selected jets preserves the unit determinant. -/
theorem windowShearedMonomialJets_det_unit (n : ℕ) [hp : Fact (windowPrime n).Prime]
    (x : FoldedRadius n → ℚ) (hx : ∀ r, x r ∈ sixGateIntegralRing (windowPrime n))
    (hxmod : ∀ r, (x r : ZMod (windowPrime n)) = (r.val : ZMod (windowPrime n)))
    (W : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ)
    (hW : IntegralMatrix (windowPrime n) W)
    (hred : ∀ i j, (W i j : ZMod (windowPrime n)) =
      (varyingMonomialJets x (windowHeadMultiplicity n) (windowHeadMultiplicity_sum n hp.out)
        i j : ZMod (windowPrime n))) :
    W.det ≠ 0 ∧ padicValRat (windowPrime n) W.det = 0 := by
  obtain ⟨hdet,hval⟩ := windowMonomialJets_det_unit n x hx hxmod
  exact det_unit_of_reduction_eq _ _ W (varyingMonomialJets_mem _ x _ _ hx)
    hW hdet hval hred

end OddZetaFour.G46.Padic
