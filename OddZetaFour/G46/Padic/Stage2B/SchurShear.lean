import OddZetaFour.G46.Padic.LocalBlocks

/-! Congruence that removes the last jet of a symmetric collision head. -/

noncomputable section
open Matrix OddZetaSix

namespace OddZetaFour.G46.Padic

def cutoffShear {ι : Type*} (u : Matrix ι Unit ℚ) (w : ℚ) : Matrix Unit ι ℚ :=
  fun _ i => -(u i () * w⁻¹)

theorem cutoffShear_entry_lower {ι : Type*} (p : ℕ) [Fact p.Prime]
    (u : Matrix ι Unit ℚ) (w : ℚ) (hu : ∀ i, AtLeast p (-5) (u i ()))
    (hw : padicValRat p w = -10) (i : ι) :
    AtLeast p 5 (cutoffShear u w () i) := by
  simpa [cutoffShear, AtLeast] using cutoff_shear_lower p (hu i) hw

theorem cutoffTail_entry_valuation (p : ℕ) [Fact p.Prime] (w : ℚ)
    (hw : padicValRat p w = -10) : padicValRat p (w⁻¹) = 10 := by simp [hw]

private theorem mul_scalarBlock {τ : Type*} (w : ℚ) (B : Matrix τ Unit ℚ) :
    B * scalarBlock w = w • B := by
  ext i j
  cases j
  simp [Matrix.mul_apply,scalarBlock, mul_comm]

/-- The top-right and bottom-right equations of the full inverse determine
the shear and remaining scalar of the symmetric head. -/
theorem cutoff_shear_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι ℚ) (a u : Matrix ι Unit ℚ) (v : Matrix Unit ι ℚ)
    (d : Matrix Unit Unit ℚ) (w : ℚ) (hw : w ≠ 0) (hA : A.transpose = A)
    (h : fromBlocks A a a.transpose d * fromBlocks C u v (scalarBlock w) = 1) :
    let S := fromBlocks (1 : Matrix ι ι ℚ) 0 (cutoffShear u w) 1
    fromBlocks A a a.transpose d = S * fromBlocks A 0 0 (scalarBlock w⁻¹) * S.transpose := by
  have hblock : fromBlocks A a a.transpose d * fromBlocks C u v (scalarBlock w) =
      fromBlocks (1 : Matrix ι ι ℚ) 0 0 (1 : Matrix Unit Unit ℚ) := by
    rw [fromBlocks_one,h]
  have h12 : A*u+a*scalarBlock w = 0 := by
    simpa only [fromBlocks_multiply,toBlocks_fromBlocks₁₂] using congrArg toBlocks₁₂ hblock
  have h22 : a.transpose*u+d*scalarBlock w = 1 := by
    simpa only [fromBlocks_multiply,toBlocks_fromBlocks₂₂] using congrArg toBlocks₂₂ hblock
  have hs : (cutoffShear u w).transpose = (-w⁻¹) • u := by
    ext i j
    cases j
    simp [cutoffShear,mul_comm]
  have ha : A * (cutoffShear u w).transpose = a := by
    rw [mul_scalarBlock w a] at h12
    rw [hs,Matrix.mul_smul,eq_neg_iff_add_eq_zero.mpr h12,smul_neg,smul_smul,
      neg_mul,inv_mul_cancel₀ hw,neg_smul,one_smul,neg_neg]
  have hat : cutoffShear u w * A = a.transpose := by
    have h := congrArg Matrix.transpose ha
    simpa only [transpose_mul,hA,transpose_transpose] using h
  have ht : a.transpose * (cutoffShear u w).transpose + scalarBlock w⁻¹ = d := by
    rw [mul_scalarBlock w d] at h22
    have h22' := congrFun (congrFun h22 ()) ()
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq] at h22'
    ext i j
    cases i
    cases j
    rw [hs,Matrix.mul_smul]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,scalarBlock]
    field_simp [hw] <;> linarith
  change fromBlocks A a a.transpose d = _
  simp [fromBlocks_transpose,fromBlocks_multiply,hat,ha,ht]

end OddZetaFour.G46.Padic
