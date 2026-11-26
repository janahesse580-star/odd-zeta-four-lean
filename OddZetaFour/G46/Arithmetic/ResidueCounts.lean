import OddZetaFour.G46.Certificate.Arithmetic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic

/-! The exact residue count represented by the integer certificate and the
uniform discrepancy between a real interval length and its lattice count. -/

open Finset

namespace OddZetaFour.G46.Arithmetic

theorem hits_eq_card (lo hi t : ℤ) (p : ℕ) (hp : 0 < p) (hlo : lo ≤ hi) :
    Certificate.hits lo hi t p =
      (((Ioc lo hi).filter (fun x : ℤ => x ≡ t [ZMOD (p : ℤ)])).card : ℤ) := by
  rw [Int.Ioc_filter_modEq_card lo hi (by exact_mod_cast hp : (0 : ℤ) < p)]
  push_cast
  simp only [← Int.cast_sub, Rat.floor_intCast_div_natCast]
  unfold Certificate.hits
  have hdiv : (lo - t) / (p : ℤ) ≤ (hi - t) / (p : ℤ) :=
    Int.ediv_le_ediv (by exact_mod_cast hp) (by omega)
  rw [max_eq_left (sub_nonneg.mpr hdiv)]

theorem hits_add_period (lo hi t k : ℤ) (p : ℕ) (hp : 0 < p) (hlo : lo ≤ hi) :
    Certificate.hits lo hi (t + k * p) p = Certificate.hits lo hi t p := by
  rw [hits_eq_card lo hi _ p hp hlo, hits_eq_card lo hi _ p hp hlo]
  have ht : t ≡ t + k * p [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨k, by ring⟩
  congr 2
  ext x
  simp only [mem_filter]
  exact and_congr_right fun _ => ⟨fun h => h.trans ht.symm, fun h => h.trans ht⟩

theorem hits_approx_width (lo hi t : ℤ) (p : ℕ) :
    |(Certificate.hits lo hi t p : ℚ) - ((hi : ℚ) - lo) / p| < 1 := by
  have hx := Int.floor_le (((hi - t : ℤ) : ℚ) / p)
  have hy := Int.floor_le (((lo - t : ℤ) : ℚ) / p)
  have hx' := Int.lt_floor_add_one (((hi - t : ℤ) : ℚ) / p)
  have hy' := Int.lt_floor_add_one (((lo - t : ℤ) : ℚ) / p)
  have hw : ((hi - t : ℤ) : ℚ) / p - ((lo - t : ℤ) : ℚ) / p =
      ((hi : ℚ) - lo) / p := by
    rw [← sub_div]
    push_cast
    ring
  rw [← hw]
  unfold Certificate.hits
  rw [← Rat.floor_intCast_div_natCast, ← Rat.floor_intCast_div_natCast, Int.cast_sub, abs_lt]
  constructor <;> linarith only [hx, hy, hx', hy']

theorem scaledWidth_rounding (a b : ℝ) (n : ℕ) :
    |((⌊b * (n : ℝ)⌋ - ⌊a * (n : ℝ)⌋ : ℤ) : ℝ) - (b-a)*n| < 1 := by
  have hx := Int.floor_le (b * (n : ℝ))
  have hy := Int.floor_le (a * (n : ℝ))
  have hx' := Int.lt_floor_add_one (b * (n : ℝ))
  have hy' := Int.lt_floor_add_one (a * (n : ℝ))
  rw [Int.cast_sub, sub_mul, abs_lt]
  constructor <;> linarith only [hx, hy, hx', hy']

end OddZetaFour.G46.Arithmetic

