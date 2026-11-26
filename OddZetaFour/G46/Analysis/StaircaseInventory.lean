import OddZetaFour.G46.Analysis.KernelValue
import OddZetaFour.G46.Analysis.RisingRatios
import Mathlib.Data.Rat.BigOperators

/-! Exact factorization of the complex kernel into normalized rising factors. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open OddZetaSix OddZetaSix.B40a.Cert Finset Polynomial

def zeroLeftRatio (n : ℕ) (b : Fin 5) (z : ℂ) : ℝ :=
  riseRatio (zeroLength b*n) ((zeroStart b : ℚ)*n+1) z

def zeroRightRatio (n : ℕ) (b : Fin 5) (z : ℂ) : ℝ :=
  riseRatio (zeroLength b*n) (2*(center n : ℚ)-(zeroEnd b : ℚ)*n) z

def denominatorRatio (n : ℕ) (b : Fin 10) (z : ℂ) : ℝ :=
  poleRatio ((46-2*offsets b)*n) (((18+offsets b)*n+1 : ℕ) : ℚ) z

theorem staircaseKernel_norm_inventory (n : ℕ) (z : ℂ) :
    ‖staircaseKernel n z‖ = 2*‖z+(center n : ℂ)‖ *
      (∏ b : Fin 5, zeroLeftRatio n b z * zeroRightRatio n b z) *
      ∏ b : Fin 10, denominatorRatio n b z := by
  have hnorm : ‖(normalization n : ℂ)‖ = (normalization n : ℝ) := by
    change ‖((normalization n : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    unfold normalization
    positivity
  unfold staircaseKernel
  rw [norm_div,norm_mul,hnorm]
  simp only [numerator,denominator,map_mul,map_prod,map_add,aeval_X,map_natCast,
    norm_mul,Complex.norm_prod]
  unfold zeroLeftRatio zeroRightRatio denominatorRatio riseRatio poleRatio normalization
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_pow,
    Rat.cast_prod,leftZeroBlock,rightZeroBlock,denominatorBlock]
  simp_rw [div_mul_div_comm,←pow_two]
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end OddZetaFour.G46.Analysis

