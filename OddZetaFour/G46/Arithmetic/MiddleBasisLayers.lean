import OddZetaFour.G46.Arithmetic.FoldedRowBudget
import OddZetaFour.G46.Arithmetic.MiddleHistogramDual
import Mathlib.Algebra.BigOperators.Intervals

/-! The exact layer form of the middle witness's factorial charge. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Finset OddZetaSix

def middleBasisRate (K : ℕ) (q : Option ℕ) (P : ℝ) : ℝ :=
  match q with
  | none => 0
  | some q => ∑ j ∈ Icc (q+1) K, (140-(j : ℝ)*P)

private theorem twice_sum_middle_layer (p n q K : ℕ) (hK : K = 140*n/p) :
    2*(∑ j ∈ Icc (q+1) K, (140*n-j*p)) =
      (K-q)*(280*n-p*(K+q+1)) := by
  by_cases h : q < K
  · let m := K-q
    have hm : 0 < m := by dsimp [m]; omega
    have he : K = q+m := by dsimp [m]; omega
    have hkp : K*p ≤ 140*n := hK ▸ Nat.div_mul_le_self _ _
    have hkp' : p*(K+q+1) ≤ 280*n := by
      calc
        _ ≤ p*(2*K) := Nat.mul_le_mul_left p (by omega)
        _ ≤ _ := by nlinarith only [hkp]
    have hh : (∑ j ∈ Icc (q+1) K, (140*n-j*p)) =
        ∑ i ∈ range m, (140*n-(q+1+i)*p) := by
      symm
      apply sum_bij (fun i _ => q+1+i)
      · intro i hi
        have : i<m := mem_range.mp hi
        exact mem_Icc.mpr (by omega)
      · intro i hi j hj hij
        omega
      · intro j hj
        obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
        exact ⟨j-(q+1), mem_range.mpr (by omega), by omega⟩
      · intros
        rfl
    rw [hh]
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    rw [Nat.cast_sub hkp']
    have hsum : (∑ i ∈ range m, ((140*n-(q+1+i)*p : ℕ) : ℤ)) =
        ∑ i ∈ range m, (140*(n : ℤ)-((q : ℤ)+1+i)*p) := by
      apply sum_congr rfl
      intro i hi
      have hi' : (q+1+i)*p ≤ 140*n := by
        have hi₀ := mem_range.mp hi
        exact (Nat.mul_le_mul_right p (by omega)).trans hkp
      rw [Nat.cast_sub hi']
      push_cast
      ring
    rw [hsum]
    have hi := congrArg (fun z : ℕ => (z : ℤ)) (Finset.sum_range_id_mul_two m)
    push_cast at hi
    rw [Nat.cast_sub hm] at hi
    norm_num at hi
    have hI := congrArg (fun z : ℤ => z*(p : ℤ)) hi
    have hKZ : (K : ℤ) = (q : ℤ)+(m : ℤ) := by exact_mod_cast he
    change _ = (m : ℤ)*(280*(n : ℤ)-(p : ℤ)*((K : ℤ)+(q : ℤ)+1))
    rw [hKZ]
    simp only [add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul]
    nlinarith only [hI]
  · have he : Icc (q+1) K = ∅ := Icc_eq_empty (by omega)
    simp [he,Nat.sub_eq_zero_of_le (by omega : K ≤ q)]

theorem middleFoldCharge_eq_layers (p n : ℕ) (q : Option ℕ) :
    middleFoldCharge p n q =
      match q with
      | none => 0
      | some q => ∑ j ∈ Icc (q+1) (140*n/p), (140*n-j*p) := by
  cases q with
  | none => rfl
  | some q =>
    dsimp only [middleFoldCharge]
    have he : 2*(70*n) = 140*n := by ring
    have he' : 4*(70*n) = 280*n := by ring
    rw [he,he',← twice_sum_middle_layer p n q _ rfl]
    omega

theorem middleBasisRate_at_scale (p n : ℕ) (q : Option ℕ) (_hp : 0 < p) (hn : 0 < n) :
    (n : ℝ)*middleBasisRate (140*n/p) q ((p : ℝ)/n) = middleFoldCharge p n q := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [middleFoldCharge_eq_layers]
  cases q with
  | none => simp [middleBasisRate]
  | some q =>
    simp only [middleBasisRate, Finset.mul_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have hK := Nat.div_mul_le_self (140*n) p
    have hj' : j*p ≤ 140*n := (Nat.mul_le_mul_right _ (mem_Icc.mp hj).2).trans hK
    rw [Nat.cast_sub hj']
    push_cast
    field_simp

theorem middleBasisRate_affine (K : ℕ) (q : Option ℕ) :
    ∃ u v : ℝ, ∀ P, middleBasisRate K q P = u*P+v := by
  cases q with
  | none => exact ⟨0,0,by simp [middleBasisRate]⟩
  | some q =>
    refine ⟨-(∑ j ∈ Icc (q+1) K, (j : ℝ)),
      ∑ j ∈ Icc (q+1) K, (140 : ℝ),?_⟩
    intro P
    simp only [middleBasisRate,sum_sub_distrib,← sum_mul,neg_mul]
    ring

theorem two_middleRowPenalty_le_charge (p n : ℕ) (hp : 0 < p) (q : Option ℕ) :
    2*sixRowPenalty (70*n) p (q.getD (140*n/p)) ≤ middleFoldCharge p n q := by
  rw [middleFoldCharge_eq_layers]
  have h := twoRowPenalty_le_sum_layers (70*n) p (q.getD (140*n/p)) hp
  have he : 2*(70*n) = 140*n := by ring
  rw [he] at h
  cases q with
  | some q => exact h
  | none => simpa [Icc_eq_empty (by omega : ¬(140*n/p+1 ≤ 140*n/p))] using h

end OddZetaFour.G46.Arithmetic
