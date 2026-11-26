import OddZetaFour.G46.Padic.Stage2B.Cut66
import OddZetaFour.G46.Padic.MatrixPerturbation

/-! The omitted jet gives an integral p^6 error after multiplying by the
actual integral jet columns. -/

noncomputable section
open Matrix OddZetaSix

namespace OddZetaFour.G46.Padic

def appendJetColumns {α ι : Type*} (Y : Matrix α ι ℚ) (z : Matrix α Unit ℚ) :
    Matrix α (ι ⊕ Unit) ℚ := fun i => Sum.elim (Y i) (z i)

theorem appendJetColumns_mul {α ι : Type*} [Fintype ι]
    (Y : Matrix α ι ℚ) (z : Matrix α Unit ℚ) (A : Matrix ι ι ℚ)
    (b : Matrix ι Unit ℚ) (c : Matrix Unit ι ℚ) (d : Matrix Unit Unit ℚ) :
    appendJetColumns Y z * fromBlocks A b c d = appendJetColumns (Y*A+z*c) (Y*b+z*d) := by
  ext i j
  cases j <;> simp [appendJetColumns,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.fromBlocks]

theorem appendJetColumns_sandwich_diag {α ι : Type*} [Fintype ι]
    (Y : Matrix α ι ℚ) (z : Matrix α Unit ℚ) (A : Matrix ι ι ℚ) (d : Matrix Unit Unit ℚ) :
    appendJetColumns Y z * fromBlocks A 0 0 d * (appendJetColumns Y z).transpose =
      Y*A*Y.transpose + z*d*z.transpose := by
  rw [appendJetColumns_mul]
  simp only [Matrix.mul_zero,add_zero]
  ext i j
  simp [appendJetColumns,Matrix.mul_apply,Fintype.sum_sum_type]

private theorem valLower_cast_zero (p : ℕ) [Fact p.Prime] {x : ℚ} (h : AtLeast p 5 x)
    (hmem : x ∈ sixGateIntegralRing p) : (x : ZMod p) = 0 := by
  by_contra hn
  have hs := (sixGateReduction_ne_zero_iff p ⟨x,hmem⟩).mp hn
  rcases h with he | he
  · exact hs.1 he
  · have hv : padicValRat p x = 0 := hs.2
    omega

theorem lastJetCut_apply {α : Type*} (p : ℕ) [Fact p.Prime]
    (B : Matrix (Fin 10 ⊕ Unit) (Fin 10 ⊕ Unit) ℚ) (cut : LastJetCut p B)
    (X : Matrix α (Fin 10) ℚ) (z : Matrix α Unit ℚ)
    (hX : IntegralMatrix p X) (hz : IntegralMatrix p z) :
    ∃ Y : Matrix α (Fin 10) ℚ, ∃ R : Matrix α α ℚ,
      IntegralMatrix p Y ∧ IntegralMatrix p R ∧
      (∀ i j, (Y i j : ZMod p) = (X i j : ZMod p)) ∧
      appendJetColumns X z * B * (appendJetColumns X z).transpose =
        Y*cut.head*Y.transpose + (p : ℚ)^6 • R := by
  let Y := X + z*cut.shear
  let S : Matrix (Fin 10 ⊕ Unit) (Fin 10 ⊕ Unit) ℚ :=
    fromBlocks (1 : Matrix (Fin 10) (Fin 10) ℚ) 0 cut.shear 1
  let t := cut.tail/(p : ℚ)^6
  let R := t • (z*z.transpose)
  have hΓ : IntegralMatrix p cut.shear := fun i j => atLeast_integral p
    (atLeast_weaken (by norm_num : (0 : ℤ) ≤ 5) (by cases i; exact cut.shear_lower j))
  have hY : IntegralMatrix p Y := fun i j => (sixGateIntegralRing p).add_mem (hX i j) ((hz.multiply hΓ) i j)
  have hred (i : α) (j : Fin 10) : (Y i j : ZMod p) = (X i j : ZMod p) := by
    change ((X i j + (z*cut.shear) i j : ℚ) : ZMod p) = _
    rw [sixGateIntegralRing_cast_add p (hX i j) ((hz.multiply hΓ) i j)]
    rw [Matrix.mul_apply, Fintype.sum_unique]
    rw [sixGateIntegralRing_cast_mul p (hz i ()) (hΓ () j),
      valLower_cast_zero p (cut.shear_lower j) (hΓ () j),mul_zero,add_zero]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ht0 : cut.tail ≠ 0 := by intro h; have hh := cut.tail_valuation; rw [h,padicValRat.zero] at hh; omega
  have ht : t ∈ sixGateIntegralRing p := by
    change 0 ≤ padicValRat p (cut.tail/(p : ℚ)^6)
    rw [padicValRat.div ht0 (pow_ne_zero _ hp0),cut.tail_valuation,
      padicValRat.pow,padicValRat.self (Fact.out : p.Prime).one_lt]
    norm_num
  have hR : IntegralMatrix p R := fun i j => (sixGateIntegralRing p).mul_mem ht
    ((hz.multiply hz.transpose) i j)
  have hscale : (p : ℚ)^6*t = cut.tail := by dsimp [t]; field_simp
  have hS : appendJetColumns X z * S = appendJetColumns Y z := by
    simp [S,appendJetColumns_mul,Y]
  have hδ : scalarBlock cut.tail = cut.tail • (1 : Matrix Unit Unit ℚ) := by
    ext ⟨⟩ ⟨⟩
    simp [scalarBlock]
  refine ⟨Y,R,hY,hR,hred,?_⟩
  calc
    _ = appendJetColumns X z * (S * fromBlocks cut.head 0 0 (scalarBlock cut.tail) * S.transpose) *
        (appendJetColumns X z).transpose :=
      congrArg (fun M => appendJetColumns X z*M*(appendJetColumns X z).transpose) cut.congruence_eq
    _ = (appendJetColumns X z*S)*fromBlocks cut.head 0 0 (scalarBlock cut.tail)*
        (appendJetColumns X z*S).transpose := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [hS,appendJetColumns_sandwich_diag,hδ,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
      change _ = Y*cut.head*Y.transpose + (p : ℚ)^6 • (t • (z*z.transpose))
      rw [smul_smul,hscale]

end OddZetaFour.G46.Padic
