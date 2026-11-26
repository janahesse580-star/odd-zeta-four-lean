import OddZetaFour.G46.Padic.Stage2B.FoldedMoments
import OddZetaFour.G46.Padic.BlockAssembly
import OddZetaFour.G46.Padic.PrimeGate

/-! Assemble local forms with variable-length blocks into the actual G46 matrix. -/

noncomputable section
open Matrix Polynomial OddZetaSix

namespace OddZetaFour.G46.Padic

def sigmaJetColumns {ι κ : Type*} {m : ι → Type*}
    (Y : ∀ r, Matrix κ (m r) ℚ) : Matrix κ (Σ r, m r) ℚ :=
  fun i j => Y j.1 i j.2

theorem sigmaJetColumns_sandwich {ι κ : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ r, Fintype (m r)]
    (Y : ∀ r, Matrix κ (m r) ℚ) (D : ∀ r, Matrix (m r) (m r) ℚ) :
    sigmaJetColumns Y * Matrix.blockDiagonal' D * (sigmaJetColumns Y).transpose =
      ∑ r, Y r * D r * (Y r).transpose := by
  classical
  have hprod (i : κ) (r : ι) (a : m r) :
      (sigmaJetColumns Y * Matrix.blockDiagonal' D) i ⟨r,a⟩ = (Y r * D r) i a := by
    rw [Matrix.mul_apply,Fintype.sum_sigma, Fintype.sum_eq_single r]
    · simp [sigmaJetColumns, Matrix.mul_apply]
    · intro s hs
      apply Finset.sum_eq_zero
      intro b _
      rw [Matrix.blockDiagonal'_apply_ne D b a hs,mul_zero]
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sigma,Matrix.sum_apply]
  simp only [hprod,Matrix.transpose_apply,sigmaJetColumns]
  apply Finset.sum_congr rfl
  intro r _
  simp [Matrix.mul_apply]

theorem reindexedJets_sandwich {ι κ : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [∀ r, Fintype (m r)]
    (e : (Σ r, m r) ≃ κ) (Y : ∀ r, Matrix κ (m r) ℚ)
    (D : ∀ r, Matrix (m r) (m r) ℚ) :
    let V := (sigmaJetColumns Y).submatrix id e.symm
    V * reindexedBlockDiagonal e D * V.transpose = ∑ r, Y r * D r * (Y r).transpose := by
  change (sigmaJetColumns Y).submatrix id e.symm *
      (Matrix.blockDiagonal' D).submatrix e.symm e.symm *
      (sigmaJetColumns Y).transpose.submatrix e.symm id = _
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,sigmaJetColumns_sandwich]

/-- Use the same integer lift at every radius. At each singular radius it
is the pole or the evaluation site of the local Taylor expansion. -/
def windowLift (n : ℕ) (r : FoldedRadius n) : ℤ := (r.val : ℤ)-windowPrime n

theorem windowLift_reduces (n : ℕ) [Fact (windowPrime n).Prime] (r : FoldedRadius n) :
    (((windowLift n r : ℤ) : ℚ) : ZMod (windowPrime n)) = (r.val : ZMod (windowPrime n)) := by
  rw [Rat.cast_intCast]
  simp [windowLift]

def foldedMomentMatrix (n : ℕ) (q : Fin 4 → ℚ) (r : FoldedRadius n) :
    Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ :=
  fun i j => foldedMoment n q (X^(2*i.val)) (X^(2*j.val)) r

theorem Hpow_eval_eq_foldedMomentMatrices (n : ℕ) [Fact (windowPrime n).Prime] (q : Fin 4 → ℚ) :
    (Hpow n).map (MvPolynomial.eval q) = ∑ r, foldedMomentMatrix n q r := by
  ext i j
  rw [Matrix.sum_apply]
  exact Hpow_eval_eq_foldedMoments n q i j

/-- Proof output of the local Laurent calculation at one folded radius. -/
structure FoldWindow (n : ℕ) (q : Fin 4 → ℚ) (r : FoldedRadius n) [Fact (windowPrime n).Prime] where
  Y : Matrix (Fin (fourRank n)) (Fin (windowHeadMultiplicity n r)) ℚ
  D : Matrix (Fin (windowHeadMultiplicity n r)) (Fin (windowHeadMultiplicity n r)) ℚ
  scaledInverse : Matrix (Fin (windowHeadMultiplicity n r)) (Fin (windowHeadMultiplicity n r)) ℚ
  remainder : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ
  Y_integral : IntegralMatrix (windowPrime n) Y
  Y_reduces : ∀ i j, (Y i j : ZMod (windowPrime n)) =
    ((taylor (windowLift n r : ℚ) (X^(2*i.val))).coeff j.val : ZMod (windowPrime n))
  scaledInverse_integral : IntegralMatrix (windowPrime n) scaledInverse
  scaledInverse_eq : D*scaledInverse = (windowPrime n : ℚ)^5 • 1
  remainder_integral : IntegralMatrix (windowPrime n) remainder
  moment_eq : foldedMomentMatrix n q r = Y*D*Y.transpose + (windowPrime n : ℚ)^6 • remainder

theorem foldWindow_of_empty_head (n : ℕ) (q : Fin 4 → ℚ) [hp : Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (hm : windowHeadMultiplicity n r = 0)
    (R : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ)
    (hR : IntegralMatrix (windowPrime n) R)
    (he : foldedMomentMatrix n q r = (windowPrime n : ℚ)^6 • R) :
    Nonempty (FoldWindow n q r) := by
  have hfalse (j : Fin (windowHeadMultiplicity n r)) : False := by have := j.isLt; omega
  refine ⟨⟨0,0,0,R,?_,?_,?_,?_,hR,?_⟩⟩
  · intro _ j
    exact (hfalse j).elim
  · intro _ j
    exact (hfalse j).elim
  · intro i _
    exact (hfalse i).elim
  · ext i _
    exact (hfalse i).elim
  · simpa using he

def foldTaylorColumns (n : ℕ) (r : FoldedRadius n) (d : ℕ) :
    Matrix (Fin (fourRank n)) (Fin d) ℚ := fun i j =>
  (taylor (windowLift n r : ℚ) (X^(2*i.val))).coeff j.val

theorem foldTaylorColumns_integral (n : ℕ) (r : FoldedRadius n) (d : ℕ)
    [Fact (windowPrime n).Prime] : IntegralMatrix (windowPrime n) (foldTaylorColumns n r d) :=
  fun _ j => (polyInSubring_taylor (polyInSubring_pow polyInSubring_X _) (intCast_mem _ _)) j.val

/-- Instantiate a local head using an already proved Taylor formula and a
right inverse scaled by p^5. A unit factor on the bilinear form is allowed. -/
theorem foldWindow_of_taylor_head (n : ℕ) (q : Fin 4 → ℚ) [Fact (windowPrime n).Prime]
    (r : FoldedRadius n)
    (D T : Matrix (Fin (windowHeadMultiplicity n r)) (Fin (windowHeadMultiplicity n r)) ℚ)
    (R : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ) (η : ℚ)
    (hη : η ≠ 0) (hηv : padicValRat (windowPrime n) η = 0)
    (hT : IntegralMatrix (windowPrime n) T) (hR : IntegralMatrix (windowPrime n) R)
    (hDT : D*T = (windowPrime n : ℚ)^5 • 1)
    (he : let Y := foldTaylorColumns n r (windowHeadMultiplicity n r)
      foldedMomentMatrix n q r = η • (Y*D*Y.transpose) + (windowPrime n : ℚ)^6 • R) :
    Nonempty (FoldWindow n q r) := by
  let Y := foldTaylorColumns n r (windowHeadMultiplicity n r)
  refine ⟨⟨Y,η • D,η⁻¹ • T,R,foldTaylorColumns_integral n r _,fun _ _ => rfl,?_,?_,hR,?_⟩⟩
  · intro i j
    exact (sixGateIntegralRing _).mul_mem (sixGateIntegralRing_inv_of_unit _ η hη hηv) (hT i j)
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hη,one_smul,hDT]
  · rw [Matrix.mul_smul,Matrix.smul_mul]
    exact he

theorem windowDecomposition_of_folds (n : ℕ) [hp : Fact (windowPrime n).Prime]
    (q : Fin 4 → ℚ) (d : ∀ r : FoldedRadius n, FoldWindow n q r) :
    Nonempty (@WindowDecomposition n q hp) := by
  classical
  let : Fact (primeIndex n).Prime := hp
  let p := windowPrime n
  let e := varyingJetIndex (windowHeadMultiplicity n) (windowHeadMultiplicity_sum n hp.out)
  let Y := (sigmaJetColumns fun r => (d r).Y).submatrix id e.symm
  let D := reindexedBlockDiagonal e fun r => (d r).D
  let T := reindexedBlockDiagonal e fun r => (d r).scaledInverse
  let R : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ := ∑ r, (d r).remainder
  have hY : IntegralMatrix p Y := by
    intro i j
    exact (d (e.symm j).1).Y_integral i (e.symm j).2
  have hred (i j : Fin (fourRank n)) : (Y i j : ZMod p) =
      (varyingMonomialJets (fun r => (windowLift n r : ℚ)) (windowHeadMultiplicity n)
        (windowHeadMultiplicity_sum n hp.out) i j : ZMod p) :=
    (d (e.symm j).1).Y_reduces i (e.symm j).2
  obtain ⟨hdet,hunit⟩ := windowShearedMonomialJets_det_unit n
    (fun r => (windowLift n r : ℚ)) (fun r => intCast_mem _ _) (windowLift_reduces n) Y hY hred
  have hT : IntegralMatrix p T := reindexedBlockDiagonal_integral p e _
    fun r => (d r).scaledInverse_integral
  have hD : D*T = (p : ℚ)^5 • 1 := reindexedBlockDiagonal_mul_scaledInverse e _ _ _
    fun r => (d r).scaledInverse_eq
  have hR : IntegralMatrix p R := by
    intro i j
    change (∑ r, (d r).remainder) i j ∈ _
    rw [Matrix.sum_apply]
    exact (sixGateIntegralRing p).sum_mem fun r _ => (d r).remainder_integral i j
  refine ⟨⟨Y,D,T,R,hY,hdet,hunit,hT,hR,hD,?_⟩⟩
  calc
    (Hpow n).map (MvPolynomial.eval q) = ∑ r, foldedMomentMatrix n q r :=
      Hpow_eval_eq_foldedMomentMatrices n q
    _ = (∑ r, (d r).Y*(d r).D*(d r).Y.transpose) + (p : ℚ)^6 • R := by
      simp_rw [(fun r => (d r).moment_eq)]
      rw [Finset.sum_add_distrib, Finset.smul_sum]
    _ = Y*D*Y.transpose + (p : ℚ)^6 • R := by
      rw [← reindexedJets_sandwich e (fun r => (d r).Y) (fun r => (d r).D)]

theorem pointwisePrimeGate_of_folds
    (h : ∀ (n : ℕ) [Fact (windowPrime n).Prime] (q : Fin 4 → ℚ),
      (∀ i, q i ∈ sixGateIntegralRing (windowPrime n)) →
      ∀ r : FoldedRadius n, Nonempty (FoldWindow n q r)) : PointwisePrimeGate := by
  classical
  apply pointwisePrimeGate_of_windowDecompositions
  intro n hp q hq
  let : Fact (windowPrime n).Prime := hp
  exact windowDecomposition_of_folds n q fun r => Classical.choice (h n q hq r)

end OddZetaFour.G46.Padic
