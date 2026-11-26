import OddZetaFour.G46.Padic.Stage2B.CollisionBlock
import OddZetaFour.G46.Padic.Stage2B.CollisionRawReduction
import OddZetaFour.G46.Padic.Stage2B.Cut66Apply

/-! The (6,6) collision contributes ten selected columns after cutting the last jet. -/

noncomputable section
set_option autoImplicit false

namespace OddZetaFour.G46.Padic

open Finset Matrix OddZetaSix Polynomial
open scoped Matrix Polynomial

private theorem collision66_headMultiplicity (n : ℕ) (r : FoldedRadius n)
    (hc : collisionCaseAt n r.val = .c66) :
    windowHeadMultiplicity n r = 10 := by
  have h₁₉ : 19*n < r.val := by
    unfold collisionCaseAt at hc
    split_ifs at hc <;> simp_all
  have h₈ : ¬ r.val ≤ 8*n := by omega
  have h₉ : ¬ r.val ≤ 9*n := by omega
  have h₁₀ : ¬ r.val ≤ 10*n := by omega
  have h₁₆ : ¬ r.val ≤ 16*n := by omega
  have h₁₇ : ¬ r.val ≤ 17*n := by omega
  have h₁₈ : ¬ r.val ≤ 18*n := by omega
  simp [windowHeadMultiplicity, zoneAt, h₈, h₉, h₁₀, h₁₆, h₁₇, h₁₈, h₁₉.not_ge, zoneHead]

/-- The actual eleven-jet formula gives a ten-column window. The shear
preserves those columns modulo p and places the last jet in the p^6 remainder. -/
theorem foldWindow_of_collision66_formula (n : ℕ) (q : Fin 4 → ℚ)
    [hp : Fact (windowPrime n).Prime] (r : FoldedRadius n) (ha : 16*n < r.val)
    (hc : collisionCaseAt n r.val = .c66)
    (hq : ∀ j, q j ∈ sixGateIntegralRing (windowPrime n))
    (hm : ∀ i j : Fin (fourRank n),
      ∃ b : ℚ, b ∈ sixGateIntegralRing (windowPrime n) ∧
        foldedMomentMatrix n q r i j =
          collisionRawLocalQuotient n r.val q
            (taylor (windowLift n r : ℚ) (X^(2*i.val)))
            (taylor (windowLift n r : ℚ) (X^(2*j.val))) + (windowPrime n : ℚ)^6*b) :
    Nonempty (FoldWindow n q r) := by
  classical
  let p := windowPrime n
  let S := sixGateIntegralRing p
  let d := windowHeadMultiplicity n r
  let e : Fin d ≃ Fin 10 := finCongr (collision66_headMultiplicity n r hc)
  let split := collision66Split
  let A := concreteCollisionHeadJet n r.val q
  let B := localHead p .c66 A.coeff
  let P := foldTaylorColumns n r CollisionCase.c66.dim
  let L := P.submatrix id (fun j : Fin 10 => split (.inl j))
  let z := P.submatrix id (fun j : Unit => split (.inr j))
  let η := collisionUnit n r.val
  have hr : r.val ≤ 39*n/2 := by have := r.isLt; omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hP : IntegralMatrix p P := foldTaylorColumns_integral n r _
  obtain ⟨g,v,w,hinv,hexpand,hv,hw,hv0⟩ := concreteCollisionHeadJet_inverse hr ha q hq
  rw [hc] at hinv hexpand
  obtain ⟨cut⟩ := lastJetCut_of_collision66 p A.coeff g v w hinv hexpand hv hw hv0
  obtain ⟨Y₀,R₁,hY₀,hR₁,hred,hcut⟩ :=
    lastJetCut_apply p (B.submatrix split split) cut L z
      (fun i j => hP i (split (.inl j))) (fun i j => hP i (split (.inr j)))
  let Y := Y₀.submatrix id e
  let D := cut.head.submatrix e e
  let T := cut.scaledInverse.submatrix e e
  have hDT : D*T = (p : ℚ)^5 • 1 := by
    change cut.head.submatrix e e * cut.scaledInverse.submatrix e e = _
    rw [Matrix.submatrix_mul_equiv, cut.scaledInverse_eq]
    change (p : ℚ)^5 • ((1 : Matrix (Fin 10) (Fin 10) ℚ).submatrix e e) = _
    rw [Matrix.submatrix_one_equiv]
  have hT : IntegralMatrix p T := fun i j => cut.scaledInverse_integral (e i) (e j)
  have hY : IntegralMatrix p Y := fun i j => hY₀ i (e j)
  have hYr (i : Fin (fourRank n)) (j : Fin d) :
      (Y i j : ZMod p) =
        ((taylor (windowLift n r : ℚ) (X^(2*i.val))).coeff j.val : ZMod p) := by
    change (Y₀ i (e j) : ZMod p) = _
    rw [hred]
    change ((taylor (windowLift n r : ℚ) (X^(2*i.val))).coeff
      (collision66Split (.inl (e j))).val : ZMod p) = _
    have hval : (e j).val = j.val := by simp [e, finCongr]
    rw [collision66Split_left, hval]
  have hcols : appendJetColumns L z = P.submatrix id split := by
    ext i j
    cases j <;> rfl
  have hshear : P*B*P.transpose = Y*D*Y.transpose + (p : ℚ)^6 • R₁ := by
    rw [hcols] at hcut
    change P.submatrix id split * B.submatrix split split *
      P.transpose.submatrix split id = _ at hcut
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] at hcut
    have hhead : Y*D*Y.transpose = Y₀*cut.head*Y₀.transpose := by
      change Y₀.submatrix id e * cut.head.submatrix e e * Y₀.transpose.submatrix e id = _
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    rw [hhead]
    exact hcut
  choose b hb hM using hm
  let R₀ : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ := fun i j => b i j
  have hM₀ : foldedMomentMatrix n q r = η • (P*B*P.transpose) + (p : ℚ)^6 • R₀ := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hM i j,
      collisionRawLocalQuotient_rescale hr ha, hc]
    have hcoef := collisionHead_jet_coefficient p .c66 A
      (taylor (windowLift n r : ℚ) (X^(2*i.val)))
      (taylor (windowLift n r : ℚ) (X^(2*j.val))) hp0
    change η * _ + (p : ℚ)^6*b i j = η * ((P*B*P.transpose) i j) + (p : ℚ)^6*b i j
    rw [← hcoef]
    congr 2
    simp only [P, B, foldTaylorColumns, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨hη,hηv⟩ := collisionUnit_properties hr ha
  have hηmem : η ∈ S := (sixGateIntegralRing_mem_iff p η).mpr hηv.ge
  have hηinv : η⁻¹ ∈ S := sixGateIntegralRing_inv_of_unit p η hη hηv
  let R := η • R₁ + R₀
  refine ⟨⟨Y, η • D, η⁻¹ • T, R, hY, hYr, ?_, ?_, ?_, ?_⟩⟩
  · exact fun i j => S.mul_mem hηinv (hT i j)
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hη, one_smul, hDT]
  · exact fun i j => S.add_mem (S.mul_mem hηmem (hR₁ i j)) (hb i j)
  · rw [hM₀, hshear]
    simp only [R, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, add_assoc]
    rw [mul_comm η ((p : ℚ)^6)]

end OddZetaFour.G46.Padic
