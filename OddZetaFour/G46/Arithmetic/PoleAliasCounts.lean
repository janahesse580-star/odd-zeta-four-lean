import OddZetaFour.G46.Arithmetic.AliasCounts
import OddZetaFour.G46.Arithmetic.CofactorWeights

/-! Exact closed pole-block counts and the correction to the half-open
certificate convention. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

/-- Total multiplicity of original poles in a centered residue class. -/
def poleAliasMultiplicity (n p : ℕ) (x : ℤ) : ℤ :=
  (((kernelPoleList n).countP fun (k : ℕ) =>
    decide ((p : ℤ) ∣ x-((center n : ℤ)-k))) : ℤ)

private theorem countP_block_eq_hits (n p : ℕ) (hp : 0 < p) (x : ℤ) (b : Fin 10) :
    (((List.range ((46-2*offsets b)*n+1)).countP fun (j : ℕ) =>
      decide ((p : ℤ) ∣ x-((center n : ℤ)-((18+offsets b)*n+1+j : ℕ)))) : ℤ) =
      Certificate.hits (-(Padic.poleRadius n b : ℤ)-1) (Padic.poleRadius n b) x p := by
  have hb := offset_le b
  have hL : (46-2*offsets b)*n = 2*Padic.poleRadius n b := by
    unfold Padic.poleRadius
    rw [← mul_assoc]
    congr 1
    omega
  have hcenter (j : ℕ) :
      (center n : ℤ)-((18+offsets b)*n+1+j : ℕ) =
        (Padic.poleRadius n b : ℤ)-j := by
    unfold center Padic.poleRadius
    push_cast [Nat.cast_sub (by omega : offsets b ≤ 23)]
    ring
  simp_rw [hcenter]
  rw [show ((List.range ((46-2*offsets b)*n+1)).countP fun (j : ℕ) =>
      decide ((p : ℤ) ∣ x-((Padic.poleRadius n b : ℤ)-j))) =
      aliasCount p (range ((46-2*offsets b)*n+1)) (fun j =>
        x-((Padic.poleRadius n b : ℤ)-j)) from
    Nat.count_eq_card_filter_range _ _]
  rw [descendingAliasCount_eq_hits p _ hp, hL]
  have he : (Padic.poleRadius n b : ℤ)-((2*Padic.poleRadius n b+1 : ℕ) : ℤ) =
      -(Padic.poleRadius n b : ℤ)-1 := by push_cast; ring
  rw [he]

theorem poleAliasMultiplicity_eq_hits (n p : ℕ) (hp : 0 < p) (x : ℤ) :
    poleAliasMultiplicity n p x =
      ∑ b : Fin 10, Certificate.hits (-(Padic.poleRadius n b : ℤ)-1)
        (Padic.poleRadius n b) x p := by
  unfold poleAliasMultiplicity kernelPoleList
  rw [List.countP_flatMap, ← Fin.sum_univ_def, Nat.cast_sum]
  simp only [Function.comp_apply, List.countP_map]
  apply sum_congr rfl
  intro b _
  exact countP_block_eq_hits n p hp x b

theorem cofactorAliasMultiplicity_add_order_eq_poleAlias (n p k : ℕ)
    (hk : k ∈ kernelPoleSet n) :
    cofactorAliasMultiplicity n p k + (poleOrder n k : ℤ) =
      poleAliasMultiplicity n p ((center n : ℤ)-k) := by
  classical
  let P (a : ℕ) : Prop := (p : ℤ) ∣ (a : ℤ)-k
  let f (a : ℕ) : ℤ := if P a then (kernelPoleOrder n a : ℤ) else 0
  have hf : f k = (poleOrder n k : ℤ) := by
    rw [← kernelPoleOrder_eq_poleOrder]
    simp [f, P]
  change (∑ a ∈ (kernelPoleSet n).erase k, f a) + (poleOrder n k : ℤ) = _
  rw [← hf, sum_erase_add _ _ hk]
  dsimp only [f]
  rw [← sum_filter]
  unfold kernelPoleSet kernelPoleOrder poleAliasMultiplicity
  have hsum := congrArg (fun m : ℕ => (m : ℤ))
    (Finset.sum_filter_count_eq_countP P (kernelPoleList n))
  simp only [Nat.cast_sum] at hsum
  rw [hsum]
  congr 1
  apply congrArg (fun pred => List.countP pred (kernelPoleList n))
  funext a
  have he : (center n : ℤ)-k-((center n : ℤ)-a) = (a : ℤ)-k := by ring
  rw [he]

/-- Switching the closed pole interval to the frozen half-open convention
is an exact single-endpoint correction. -/
theorem hits_closed_eq_hits_add_endpoint (lo hi t : ℤ) (p : ℕ)
    (hp : 0 < p) (hlo : lo ≤ hi) :
    Certificate.hits (lo-1) hi t p = Certificate.hits lo hi t p +
      if lo ≡ t [ZMOD (p : ℤ)] then 1 else 0 := by
  rw [hits_eq_card (lo-1) hi t p hp (by omega), hits_eq_card lo hi t p hp hlo]
  have he : Ioc (lo-1) hi = insert lo (Ioc lo hi) := by
    ext z
    simp only [mem_Ioc, mem_insert]
    omega
  rw [he, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]
    · norm_num
    · simp
  · ring

theorem poleAliasMultiplicity_eq_halfOpen_off_walls (n p : ℕ) (hp : 0 < p) (x : ℤ)
    (hw : ∀ b : Fin 10, ¬ (-(Padic.poleRadius n b : ℤ) ≡ x [ZMOD (p : ℤ)])) :
    poleAliasMultiplicity n p x =
      ∑ b : Fin 10, Certificate.hits (-(Padic.poleRadius n b : ℤ)) (Padic.poleRadius n b) x p := by
  rw [poleAliasMultiplicity_eq_hits n p hp x]
  apply sum_congr rfl
  intro b _
  rw [hits_closed_eq_hits_add_endpoint _ _ _ p hp (by omega), ite_eq_right (hw b), add_zero]

end OddZetaFour.G46.Arithmetic

