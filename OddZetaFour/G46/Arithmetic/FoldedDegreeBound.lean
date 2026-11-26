import OddZetaFour.G46.Arithmetic.RadiusWallSet
import OddZetaFour.G46.Arithmetic.FoldedFactorization
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Batteries.Tactic.OpenPrivate

/-! The degree of a folded modulus is at most the pole multiplicity in one
signed residue class. For a nonzero folded radius at an odd prime the two
sets have the same number of slots, but the upper bound also handles zero. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Finset Padic

open private poleOrder_unsigned from OddZetaFour.G46.Arithmetic.FoldedFactorization

/-- Original pole addresses in the single residue class with representative `x`. -/
def poleResidueClass (n p : ℕ) (x : ℤ) : Finset ℕ :=
  (kernelPoleSet n).filter (fun k => centeredPole n k ≡ x [ZMOD (p : ℤ)])

theorem poleAliasMultiplicity_eq_sum_poleResidueClass (n p : ℕ) (x : ℤ) :
    poleAliasMultiplicity n p x = (∑ k ∈ poleResidueClass n p x, poleOrder n k : ℕ) := by
  unfold poleAliasMultiplicity poleResidueClass kernelPoleSet
  simp only [← kernelPoleOrder_eq_poleOrder, kernelPoleOrder]
  rw [Finset.sum_filter_count_eq_countP]
  congr 1
  apply congrArg (fun P => (kernelPoleList n).countP P)
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Int.modEq_iff_dvd, centeredPole]

theorem unsignedPoleRadius_reflection (n k : ℕ) (hk : k ∈ kernelPoleSet n) :
    unsignedPoleRadius n (kernelReflectedPole n k) = unsignedPoleRadius n k := by
  have h := centeredPole_reflection n k hk
  unfold centeredPole at h
  unfold unsignedPoleRadius
  omega

theorem fiberSquaredRadii_eq_residueClass (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) :
    fiberSquaredRadii n p hp r = (poleResidueClass n p r.val).image (unsignedPoleRadius n) := by
  ext s
  simp only [fiberSquaredRadii,mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    have hK : k ∈ kernelPoleSet n := (mem_filter.mp hk).1
    rcases poleFiber_centered_congruence n p k hp r hk with h | h
    · exact ⟨k,mem_filter.mpr ⟨hK,h⟩,rfl⟩
    · refine ⟨kernelReflectedPole n k,mem_filter.mpr ⟨(kernel_pole_mem_reflection _ _).2 hK,?_⟩,
        unsignedPoleRadius_reflection n k hK⟩
      rw [centeredPole_reflection n k hK]
      simpa only [centeredPole,neg_neg] using h.neg
  · rintro ⟨k,hk,rfl⟩
    have ⟨hK,h⟩ := mem_filter.mp hk
    exact ⟨k,mem_filter.mpr ⟨hK,(foldMod_eq_of_modEq hp h).trans
      (foldMod_representative p hp r)⟩,rfl⟩

theorem fiberDegree_le_poleAliasMultiplicity (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) :
    (fiberDegree n p hp r : ℤ) ≤ poleAliasMultiplicity n p r.val := by
  rw [fiberDegree_eq_sum, fiberSquaredRadii_eq_residueClass,
    poleAliasMultiplicity_eq_sum_poleResidueClass]
  exact_mod_cast (calc
    (∑ s ∈ (poleResidueClass n p r.val).image (unsignedPoleRadius n), poleOrder n (center n-s))
      ≤ ∑ k ∈ poleResidueClass n p r.val, poleOrder n (center n-unsignedPoleRadius n k) :=
      sum_image_le_of_nonneg (g := unsignedPoleRadius n) (f := fun s => poleOrder n (center n-s))
        (fun _ _ => Nat.zero_le _)
    _ = _ := sum_congr rfl (fun k hk => poleOrder_unsigned n k (mem_filter.mp hk).1))

end OddZetaFour.G46.Arithmetic
