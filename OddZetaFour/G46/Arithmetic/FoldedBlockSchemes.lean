import OddZetaFour.G46.Arithmetic.EvenFoldBounds

/-! At a fixed dual cutoff, the better of two legitimate local descriptions
may be chosen independently in each folded class. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

structure FoldedBlockScheme (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) where
  shift : ℤ
  slot : Fin (fiberDegree n p hp r) → ℚ

def FoldedBlockScheme.penalty {n p : ℕ} {hp : 0 < p} {r : Fin (p/2+1)}
    (D : FoldedBlockScheme n p hp r) (q : ℕ) (cutoff : ℚ) : ℚ :=
  ∑ a, max 0 (cutoff-(D.slot a-2*min (evenFoldSlotDegree n p hp ⟨r,a⟩ : ℚ) q))

def FoldedBlockScheme.Valid {n p : ℕ} {hp : 0 < p} {r : Fin (p/2+1)}
    (D : FoldedBlockScheme n p hp r) : Prop :=
  (p : ℤ) ∣ D.shift-(r.val : ℤ)^2 ∧
    ∀ a b, GaussAtLeast p ((D.slot a+D.slot b)/2)
      (foldedMomentBlockAt n p hp (fun _ => D.shift) r a b)

def foldedBasisCharge (n p q : ℕ) : ℚ :=
  2*∑ i : Fin (fourRank n), max 0 (((2*i.val/p : ℕ) : ℚ)-q)

/-- The local descriptions may shift to different integer representatives.
Their respective penalties must be evaluated before taking the minimum. -/
theorem Hpoly_gauss_of_min_foldedBlock_penalties (n p q : ℕ) [Fact p.Prime]
    (hp : 0 < p) (hp2 : 2 < p) (hsq : 140*n ≤ p^2) (cutoff : ℚ)
    (D₁ D₂ : ∀ r, FoldedBlockScheme n p hp r)
    (hD₁ : ∀ r, (D₁ r).Valid) (hD₂ : ∀ r, (D₂ r).Valid) :
    GaussAtLeast p (-(foldedBasisCharge n p q - (fourRank n : ℚ)*cutoff +
      ∑ r, min ((D₁ r).penalty q cutoff) ((D₂ r).penalty q cutoff))) (Hpoly n).det := by
  let D (r : Fin (p/2+1)) :=
    if (D₁ r).penalty q cutoff ≤ (D₂ r).penalty q cutoff then D₁ r else D₂ r
  have hv (r : Fin (p/2+1)) : (D r).Valid := by
    unfold D
    split_ifs
    · exact hD₁ r
    · exact hD₂ r
  have hp' (r : Fin (p/2+1)) : (D r).penalty q cutoff =
      min ((D₁ r).penalty q cutoff) ((D₂ r).penalty q cutoff) := by
    unfold D
    split_ifs with H
    · exact (min_eq_left H).symm
    · exact (min_eq_right (le_of_not_ge H)).symm
  let s (u : FoldedSlot n p hp) : ℚ := (D u.1).slot u.2
  let shift (r : Fin (p/2+1)) : ℤ := (D r).shift
  have h := Hpoly_gauss_of_signedFoldedBlocksAt n p q hp hp2 hsq shift
    (fun r => (hv r).1) s cutoff (fun r a b => by
      simpa only [s,shift,foldedMomentBlockAt] using (hv r).2 a b)
  have he : (∑ u : FoldedSlot n p hp, max 0
      (cutoff-(s u-2*min (evenFoldSlotDegree n p hp u : ℚ) q))) =
      ∑ r, min ((D₁ r).penalty q cutoff) ((D₂ r).penalty q cutoff) := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl (fun r _ => hp' r)
  rw [he] at h
  convert h using 1
  unfold foldedBasisCharge
  ring

theorem signedPrimeExponent_le_min_foldedBlock_penalties (n p q : ℕ) [Fact p.Prime]
    (hp : 0 < p) (hp2 : 2 < p) (hsq : 140*n ≤ p^2) (cutoff : ℚ)
    (D₁ D₂ : ∀ r, FoldedBlockScheme n p hp r)
    (hD₁ : ∀ r, (D₁ r).Valid) (hD₂ : ∀ r, (D₂ r).Valid)
    (hB : 0 ≤ foldedBasisCharge n p q - (fourRank n : ℚ)*cutoff +
      ∑ r, min ((D₁ r).penalty q cutoff) ((D₂ r).penalty q cutoff)) :
    signedPrimeExponent n p ≤
      ((foldedBasisCharge n p q - (fourRank n : ℚ)*cutoff +
        ∑ r, min ((D₁ r).penalty q cutoff) ((D₂ r).penalty q cutoff) : ℚ) : ℝ) :=
  signedPrimeExponent_le_of_Hpoly_gauss n p _ hB
    (Hpoly_gauss_of_min_foldedBlock_penalties n p q hp hp2 hsq cutoff D₁ D₂ hD₁ hD₂)

end OddZetaFour.G46.Arithmetic

