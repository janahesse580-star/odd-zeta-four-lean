import OddZetaFour.G46.Padic.MatrixPerturbation
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Scaling and summing the local blocks over a varying Hermite index. -/

noncomputable section
open OddZetaSix

namespace OddZetaFour.G46.Padic

open Matrix

def reindexedBlockDiagonal {ι κ : Type*} {m : ι → Type*} [DecidableEq ι]
    (e : (Σ r, m r) ≃ κ) (D : ∀ r, Matrix (m r) (m r) ℚ) : Matrix κ κ ℚ :=
  reindex e e (blockDiagonal' D)

theorem reindexedBlockDiagonal_integral {ι κ : Type*} {m : ι → Type*} [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (e : (Σ r, m r) ≃ κ) (T : ∀ r, Matrix (m r) (m r) ℚ)
    (hT : ∀ r, IntegralMatrix p (T r)) : IntegralMatrix p (reindexedBlockDiagonal e T) := by
  intro i j
  rw [reindexedBlockDiagonal, reindex_apply, submatrix_apply, blockDiagonal'_apply]
  split
  · exact hT _ _ _
  · exact (sixGateIntegralRing p).zero_mem

theorem reindexedBlockDiagonal_mul_scaledInverse {ι κ : Type*} {m : ι → Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [∀ r, Fintype (m r)] [∀ r, DecidableEq (m r)]
    (e : (Σ r, m r) ≃ κ) (D T : ∀ r, Matrix (m r) (m r) ℚ)
    (c : ℚ) (h : ∀ r, D r * T r = c • 1) :
    reindexedBlockDiagonal e D * reindexedBlockDiagonal e T = c • 1 := by
  have hb : blockDiagonal' D * blockDiagonal' T = (c • 1 : Matrix (Σ r, m r) _ ℚ) := by
    rw [← blockDiagonal'_mul]
    simp_rw [h]
    exact (blockDiagonal'_smul c (1 : ∀ r, Matrix (m r) (m r) ℚ)).trans
      (by rw [blockDiagonal'_one])
  let f := reindexAlgEquiv ℚ ℚ e
  change f (blockDiagonal' D) * f (blockDiagonal' T) = _
  rw [← map_mul, hb, map_smul, map_one]

end OddZetaFour.G46.Padic
