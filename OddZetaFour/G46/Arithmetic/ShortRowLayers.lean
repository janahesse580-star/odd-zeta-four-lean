import OddZetaFour.G46.Model
import OddZetaFour.G46.Arithmetic.FoldedRowBudget
import OddZetaFour.G46.Arithmetic.ShortWindowModel

/-! The even-factorial row loss is bounded by the exact affine layers of the
short-window checker. -/

noncomputable section

open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

def shortBasisAt (p D : ℤ) (q : ℕ) : ℤ :=
  (List.range ((140*D/p).toNat-q)).foldl (fun b j => b+140*D-(q+j+1 : ℕ)*p) 0

theorem shortNumeratorAt_eq_basis_penalty (r : Certificate.ShortRow) (p D : ℤ) :
    shortNumeratorAt r p D = shortBasisAt p D r.q - 70*D*r.cutoff +
      (Certificate.segments (0 :: p/2 :: Certificate.endpoints.map
        (fun v => min ((v*D)%p) ((-v*D)%p)))).foldl (fun s (l,u) =>
        s+(u-l)*Certificate.shortPenalty ((l+u)/2) p D r.q r.cutoff
          (31*r.a.den ≤ r.a.num)) 0 := rfl

private theorem basis_foldl_sum (l : List ℕ) (p D : ℤ) (q : ℕ) (a : ℤ) :
    l.foldl (fun b j => b+140*D-(q+j+1 : ℕ)*p) a =
      a + (l.map (fun j => 140*D-(q+j+1 : ℕ)*p)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

theorem shortBasisAt_eq_sum (p D : ℤ) (q : ℕ) :
    shortBasisAt p D q = ∑ j ∈ range ((140*D/p).toNat-q),
      (140*D-(q+j+1 : ℕ)*p) := by
  rw [shortBasisAt, basis_foldl_sum, zero_add]
  exact (List.sum_toFinset _ List.nodup_range).symm.trans (by rw [List.toFinset_range])

theorem shortBasisAt_scale (p D k : ℤ) (hk : 0 < k) (q : ℕ) :
    shortBasisAt (k*p) (k*D) q = k*shortBasisAt p D q := by
  rw [shortBasisAt_eq_sum, shortBasisAt_eq_sum, Finset.mul_sum]
  have he : 140*(k*D)/(k*p) = 140*D/p := by
    rw [show 140*(k*D)= k*(140*D) by ring, Int.mul_ediv_mul_of_pos _ _ hk]
  rw [he]
  exact sum_congr rfl (fun j _ => by ring)

theorem twoEvenRowPenalty_le_shortBasis (n p q : ℕ) (hp : 0 < p) :
    2 * (∑ i : Fin (fourRank n), max 0 (((2*i.val/p : ℕ) : ℚ)-q)) ≤
      (shortBasisAt p n q : ℚ) := by
  have he (i : Fin (fourRank n)) :
      max 0 (((2*i.val/p : ℕ) : ℚ)-q) = ((2*i.val/p-q : ℕ) : ℚ) := by
    by_cases hq : q ≤ 2*i.val/p
    · rw [Nat.cast_sub hq, max_eq_right (sub_nonneg.mpr (by exact_mod_cast hq))]
    · have h := Nat.le_of_not_ge hq
      rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
        max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  simp_rw [he]
  have hz := twoRowPenalty_le_sum_layers (fourRank n) p q hp
  unfold sixRowPenalty at hz
  have hN : 2*fourRank n = 140*n := by unfold fourRank; omega
  rw [hN] at hz
  have hsum : shortBasisAt p n q =
      ∑ j ∈ Icc (q+1) (140*n/p), ((140*n-j*p : ℕ) : ℤ) := by
    rw [shortBasisAt_eq_sum]
    have hdiv : (140*(n : ℤ)/(p : ℤ)).toNat = 140*n/p := by norm_cast
    rw [hdiv]
    refine sum_bij (fun j _ => q+j+1) (fun j hj => ?_) (fun i hi j hj h => ?_)
      (fun j hj => ?_) (fun j hj => ?_)
    · rw [mem_range] at hj
      rw [mem_Icc]
      omega
    · omega
    · rw [mem_Icc] at hj
      refine ⟨j-(q+1), mem_range.mpr (by omega), by omega⟩
    · rw [mem_range] at hj
      rw [Nat.cast_sub ((Nat.le_div_iff_mul_le hp).mp (by omega))]
      push_cast
      ring
  rw [hsum]
  exact_mod_cast hz

end OddZetaFour.G46.Arithmetic
