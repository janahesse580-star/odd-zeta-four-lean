import OddZetaSix.SixFolded

/-! The exact finite row count underlying the short-window factorial budget. -/

namespace OddZetaFour.G46.Arithmetic

open Finset OddZetaSix

private theorem rowLevels (h p q : ℕ) (i : Fin h) :
    2 * i.val / p - q =
      ∑ j ∈ Icc (q + 1) (2 * h / p), if j ≤ 2 * i.val / p then (1 : ℕ) else 0 := by
  have hi : 2 * i.val / p ≤ 2 * h / p :=
    Nat.div_le_div_right (Nat.mul_le_mul_left 2 i.isLt.le)
  have hfilter :
      (Icc (q + 1) (2 * h / p)).filter (fun j => j ≤ 2 * i.val / p) =
      Icc (q + 1) (2 * i.val / p) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [Finset.sum_ite, hfilter]
  simp [Nat.card_Icc]

private theorem rowLevel_count (h p : ℕ) (hp : 0 < p) (j : ℕ) :
    (∑ i : Fin h, if j ≤ 2 * i.val / p then 1 else 0) = h - (j * p + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if j ≤ 2 * i / p then (1 : ℕ) else 0) h]
  have hfilter : (range h).filter (fun i => j ≤ 2 * i / p) = Ico ((j * p + 1) / 2) h := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.le_div_iff_mul_le hp]
    omega
  rw [Finset.sum_ite, hfilter]
  simp [Nat.card_Ico]

/-- Each layer j has exactly h minus ceil(j p / 2) selected rows. -/
theorem rowPenalty_eq_sum_levels (h p q : ℕ) (hp : 0 < p) :
    sixRowPenalty h p q =
      ∑ j ∈ Icc (q + 1) (2 * h / p), (h - (j * p + 1) / 2) := by
  unfold sixRowPenalty
  simp_rw [rowLevels h p q]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => rowLevel_count h p hp j)

/-- The affine budget used by a short-window row bounds twice the row loss. -/
theorem twoRowPenalty_le_sum_layers (h p q : ℕ) (hp : 0 < p) :
    2 * sixRowPenalty h p q ≤ ∑ j ∈ Icc (q + 1) (2 * h / p), (2 * h - j * p) := by
  rw [rowPenalty_eq_sum_levels h p q hp, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  omega

end OddZetaFour.G46.Arithmetic

