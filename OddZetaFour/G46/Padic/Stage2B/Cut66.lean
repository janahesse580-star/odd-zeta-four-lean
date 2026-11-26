import OddZetaFour.G46.Padic.Stage2B.SchurShear

/-! The eleven-jet collision head cut at its final index. -/

noncomputable section
open Matrix OddZetaSix

namespace OddZetaFour.G46.Padic

theorem localHead_transpose (p : ℕ) (c : CollisionCase) (a : ℕ → ℚ) (hp : (p : ℚ) ≠ 0) :
    (localHead p c a).transpose = localHead p c a := by
  ext i j
  rw [Matrix.transpose_apply,localHead_apply p c a i j hp,localHead_apply p c a j i hp]
  have he : c.base+(j : ℤ)+(i : ℤ) = c.base+(i : ℤ)+(j : ℤ) := by ring
  have hk : c.dim-1-(j : ℕ)-(i : ℕ) = c.dim-1-(i : ℕ)-(j : ℕ) := by omega
  rw [he,hk,Nat.add_comm j.val i.val]

def collision66Split : Fin 10 ⊕ Unit ≃ Fin CollisionCase.c66.dim :=
  (Equiv.sumCongr (Equiv.refl (Fin 10)) finOneEquiv.symm).trans finSumFinEquiv

theorem collision66Split_left (i : Fin 10) : (collision66Split (.inl i)).val = i.val := by
  rfl

theorem collision66Split_last : collision66Split (.inr ()) = collision66Last := by
  rfl

/-- Local data from the exact Schur reduction. The only omitted direction
contributes the scalar `tail` and has valuation 10. -/
structure LastJetCut (p : ℕ) [Fact p.Prime] (B : Matrix (Fin 10 ⊕ Unit) (Fin 10 ⊕ Unit) ℚ) where
  head : Matrix (Fin 10) (Fin 10) ℚ
  scaledInverse : Matrix (Fin 10) (Fin 10) ℚ
  shear : Matrix Unit (Fin 10) ℚ
  tail : ℚ
  scaledInverse_eq : head * scaledInverse = (p : ℚ)^5 • 1
  scaledInverse_integral : ∀ i j, scaledInverse i j ∈ sixGateIntegralRing p
  shear_lower : ∀ i, AtLeast p 5 (shear () i)
  tail_valuation : padicValRat p tail = 10
  congruence_eq :
    let S := fromBlocks (1 : Matrix (Fin 10) (Fin 10) ℚ) 0 shear 1
    B = S * fromBlocks head 0 0 (scalarBlock tail) * S.transpose

theorem lastJetCut_of_collision66 (p : ℕ) [Fact p.Prime]
    (a g v w : ℕ → ℚ) (hinv : TruncatedInverse CollisionCase.c66.dim a g)
    (hexpand : ReciprocalExpansion p .c66 g v w) (hv : ∀ j : ℕ, AtLeast p (j : ℤ) (v j))
    (hw : ∀ j, w j ∈ sixGateIntegralRing p) (hv0 : v 0 = 1) :
    Nonempty (LastJetCut p ((localHead p .c66 a).submatrix collision66Split collision66Split)) := by
  let e := collision66Split
  let B := (localHead p .c66 a).submatrix e e
  let K := (localInverse p .c66 g).submatrix e e
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hBK : B*K = 1 := by
    change (localHead p .c66 a).submatrix e e * (localInverse p .c66 g).submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv, localHead_mul_inverse p .c66 a g hp0 hinv,
      Matrix.submatrix_one_equiv]
  have hsym : B.transpose = B := by
    change (localHead p .c66 a).transpose.submatrix e e = _
    rw [localHead_transpose p .c66 a hp0]
  let A := B.toBlocks₁₁
  let b := B.toBlocks₁₂
  let d := B.toBlocks₂₂
  let C := K.toBlocks₁₁
  let u := K.toBlocks₁₂
  let t := K.toBlocks₂₁
  let ω := K.toBlocks₂₂ () ()
  have hA : A.transpose = A := by
    exact congrArg Matrix.toBlocks₁₁ hsym
  have hb : b.transpose = B.toBlocks₂₁ := by
    exact congrArg Matrix.toBlocks₂₁ hsym
  have hB : fromBlocks A b b.transpose d = B := by
    rw [hb]
    exact Matrix.fromBlocks_toBlocks B
  have hw' : scalarBlock ω = K.toBlocks₂₂ := by ext ⟨⟩ ⟨⟩; rfl
  have hK : fromBlocks C u t (scalarBlock ω) = K := by
    rw [hw']
    exact Matrix.fromBlocks_toBlocks K
  have hpair : fromBlocks A b b.transpose d * fromBlocks C u t (scalarBlock ω) = 1 := by
    rwa [hB,hK]
  have heω : ω = localInverse p .c66 g collision66Last collision66Last := by
    change localInverse p .c66 g (e (.inr ())) (e (.inr ())) = _
    rw [collision66Split_last]
  obtain ⟨hω,hval⟩ := localInverse_corner p g v w hexpand hv hw hv0
  rw [← heω] at hω hval
  have hC (i j : Fin 10) : AtLeast p (-5) (C i j) := by
    change AtLeast p (-5) (localInverse p .c66 g (e (.inl i)) (e (.inl j)))
    apply localInverse_lower p .c66 g v w hexpand hv hw
    simp [e,collision66Split_left,ne_of_lt i.isLt]
  have hu (i : Fin 10) : AtLeast p (-5) (u i ()) := by
    change AtLeast p (-5) (localInverse p .c66 g (e (.inl i)) (e (.inr ())))
    apply localInverse_lower p .c66 g v w hexpand hv hw
    simp [e,collision66Split_left,ne_of_lt i.isLt]
  have ht (j : Fin 10) : AtLeast p (-5) (t () j) := by
    change AtLeast p (-5) (localInverse p .c66 g (e (.inr ())) (e (.inl j)))
    apply localInverse_lower p .c66 g v w hexpand hv hw
    simp [e,collision66Split_left,ne_of_lt j.isLt]
  refine ⟨⟨A, (p : ℚ)^5 • cutoffInverse C u t ω, cutoffShear u ω, ω⁻¹, ?_,
    ?_, cutoffShear_entry_lower p u ω hu hval, cutoffTail_entry_valuation p ω hval, ?_⟩⟩
  · rw [Matrix.mul_smul,(cutoff_inverse_and_det A C b u b.transpose t d ω hω hpair).1]
  · intro i j
    exact cutoffInverse_smul_integral p C u t ω hC hu ht hval i j
  · have he := cutoff_shear_congruence A C b u t d ω hω hA hpair
    rw [hB] at he
    exact he

end OddZetaFour.G46.Padic
