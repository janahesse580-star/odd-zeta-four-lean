import OddZetaFour.G46.Padic.LocalBlocks
import OddZetaFour.G46.Padic.MatrixPerturbation

/-! The isolated Hasse block with d = 5 minus the order of the zero. -/

noncomputable section
open OddZetaSix Matrix

namespace OddZetaFour.G46.Padic

def isolatedCore (d : ℕ) (a : ℕ → ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  upperToeplitz d a * reverseHead d

def isolatedHead (p d : ℕ) (a : ℕ → ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  primeDiagonal p (fun i => (i : ℤ)-4) * isolatedCore d a *
    primeDiagonal p (fun j => (j : ℤ)+1-(d : ℤ))

theorem isolatedHead_apply (p d : ℕ) (a : ℕ → ℚ) (i j : Fin d) (hp : (p : ℚ) ≠ 0) :
    isolatedHead p d a i j =
      if (i : ℕ)+(j : ℕ) < d then
        (p : ℚ)^(-3-(d : ℤ)+(i : ℤ)+(j : ℤ))*a (d-1-(i : ℕ)-(j : ℕ))
      else 0 := by
  simp only [isolatedHead, isolatedCore, primeDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_reverseHead_apply, upperToeplitz, Fin.val_rev]
  have hj := j.isLt
  by_cases h : (i : ℕ)+(j : ℕ) < d
  · have h' : (i : ℕ) ≤ d-((j : ℕ)+1) := by omega
    have hk : d-((j : ℕ)+1)-(i : ℕ) = d-1-(i : ℕ)-(j : ℕ) := by omega
    have he : -3-(d : ℤ)+(i : ℤ)+(j : ℤ) = ((i : ℤ)-4)+((j : ℤ)+1-(d : ℤ)) := by ring
    rw [ite_eq_left h, ite_eq_left h', hk, he, zpow_add₀ hp]
    ring
  · have h' : ¬(i : ℕ) ≤ d-((j : ℕ)+1) := by omega
    simp [h, h']

theorem isolatedCore_det_unit (p d : ℕ) [Fact p.Prime] (a : ℕ → ℚ)
    (ha : a 0 ≠ 0) (hv : padicValRat p (a 0) = 0) :
    (isolatedCore d a).det ≠ 0 ∧ padicValRat p (isolatedCore d a).det = 0 := by
  obtain ⟨hr,hvr⟩ := reverseHead_det_unit d p
  have ht := pow_ne_zero d ha
  rw [isolatedCore, Matrix.det_mul,upperToeplitz_det]
  exact ⟨mul_ne_zero ht hr, by rw [padicValRat.mul ht hr,padicValRat.pow,hv,hvr]; simp⟩

theorem isolatedHead_det_valuation (p d : ℕ) [Fact p.Prime] (a : ℕ → ℚ)
    (hd₀ : 3 ≤ d) (hd₁ : d ≤ 5) (ha : a 0 ≠ 0) (hv : padicValRat p (a 0) = 0) :
    (isolatedHead p d a).det ≠ 0 ∧ padicValRat p (isolatedHead p d a).det = -4 * (d : ℤ) := by
  obtain ⟨hL,vL⟩ := primeDiagonal_det_val p (fun i : Fin d => (i : ℤ)-4)
  obtain ⟨hR,vR⟩ := primeDiagonal_det_val p (fun j : Fin d => (j : ℤ)+1-(d : ℤ))
  obtain ⟨hM,vM⟩ := isolatedCore_det_unit p d a ha hv
  have hs : (∑ i : Fin d, ((i : ℤ)-4)) + (∑ j : Fin d, ((j : ℤ)+1-(d : ℤ))) = -4*(d : ℤ) := by
    interval_cases d <;> norm_num [Fin.sum_univ_succ]
  simp only [isolatedHead, Matrix.det_mul]
  refine ⟨mul_ne_zero (mul_ne_zero hL hM) hR, ?_⟩
  rw [padicValRat.mul (mul_ne_zero hL hM) hR, padicValRat.mul hL hM, vL,vM,vR,add_zero,hs]

private theorem primeDiagonal_integral (p d : ℕ) [Fact p.Prime] (e : Fin d → ℤ)
    (he : ∀ i, 0 ≤ e i) : IntegralMatrix p (primeDiagonal p e) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [primeDiagonal] using atLeast_integral p (atLeast_weaken (he i) (atLeast_prime_zpow p (e i)))
  · simpa [primeDiagonal, Matrix.diagonal_apply_ne _ hij] using (sixGateIntegralRing p).zero_mem

theorem isolatedHead_rightInverse_integral (p d : ℕ) [Fact p.Prime] (a : ℕ → ℚ)
    (hd : d ≤ 5) (ha : a 0 ≠ 0) (hv : padicValRat p (a 0) = 0)
    (hcoeff : ∀ k, a k ∈ sixGateIntegralRing p) :
    ∃ T : Matrix (Fin d) (Fin d) ℚ, IntegralMatrix p T ∧ isolatedHead p d a * T = 1 := by
  let L := primeDiagonal p (fun i : Fin d => (i : ℤ)-4)
  let R := primeDiagonal p (fun i : Fin d => (i : ℤ)+1-(d : ℤ))
  let Li := primeDiagonal p (fun i : Fin d => -((i : ℤ)-4))
  let Ri := primeDiagonal p (fun i : Fin d => -((i : ℤ)+1-(d : ℤ)))
  let M := isolatedCore d a
  let Mi : Matrix (Fin d) (Fin d) ℚ := M.det⁻¹ • M.adjugate
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hL : L * Li = 1 := primeDiagonal_cancel p _ hp
  have hR : R * Ri = 1 := primeDiagonal_cancel p _ hp
  have hML : IntegralMatrix p M := by
    apply IntegralMatrix.multiply
    · intro i j
      unfold upperToeplitz
      split
      · exact hcoeff _
      · exact (sixGateIntegralRing p).zero_mem
    · intro i j
      unfold reverseHead
      split
      · exact (sixGateIntegralRing p).one_mem
      · exact (sixGateIntegralRing p).zero_mem
  obtain ⟨hm,hvm⟩ := isolatedCore_det_unit p d a ha hv
  have hMi : IntegralMatrix p Mi := scaledAdjugate_integral p M hML hm hvm
  have hM : M * Mi = 1 := by
    change M * (M.det⁻¹ • M.adjugate) = 1
    rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ hm,one_smul]
  have hi (i : Fin d) : (i : ℤ) < (d : ℤ) := by exact_mod_cast i.isLt
  have hLi : IntegralMatrix p Li := primeDiagonal_integral p d _ (fun i => by have := hi i; omega)
  have hRi : IntegralMatrix p Ri := primeDiagonal_integral p d _ (fun i => by have := hi i; omega)
  refine ⟨Ri*Mi*Li, (hRi.multiply hMi).multiply hLi, ?_⟩
  change L*M*R*(Ri*Mi*Li) = 1
  calc
    _ = L*(M*((R*Ri)*(Mi*Li))) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hR,Matrix.one_mul,← Matrix.mul_assoc M Mi,hM,Matrix.one_mul,hL]

end OddZetaFour.G46.Padic
