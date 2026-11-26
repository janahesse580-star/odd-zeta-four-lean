import OddZetaFour.G46.Identity.Evaluation
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

namespace OddZetaFour.G46

open Polynomial Finset OddZetaSix

private theorem left_block_linear_factor (n k : ℕ) (b : Fin 5)
    (hk : 1 ≤ k) (hkn : k ≤ 10*n) :
    X + C (k : ℚ) ∣ leftZeroBlock n b := by
  have hs : zeroStart b ≤ 0 := by fin_cases b <;> decide
  have he : 10 ≤ zeroEnd b := by fin_cases b <;> decide
  have hl : (zeroLength b : ℤ) = (zeroEnd b : ℤ) - zeroStart b := by
    exact Int.toNat_of_nonneg (by omega)
  let z : ℤ := (k : ℤ) - zeroStart b * (n : ℤ) - 1
  have hmul := mul_nonpos_of_nonpos_of_nonneg hs (Int.natCast_nonneg n)
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hright : (k : ℤ) ≤ (zeroEnd b : ℤ) * (n : ℤ) := by
    exact_mod_cast hkn.trans (Nat.mul_le_mul_right n he)
  have hlen : (zeroLength b : ℤ) * (n : ℤ) =
      (zeroEnd b : ℤ) * (n : ℤ) - zeroStart b * (n : ℤ) := by
    rw [hl, sub_mul]
  have hj : z.toNat < zeroLength b * n := by
    have hj' : z < (zeroLength b : ℤ) * (n : ℤ) := by
      dsimp [z]
      omega
    have hh : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
    rw [← hh] at hj'
    exact_mod_cast hj'
  have hshift : (zeroStart b : ℚ) * n + 1 + (z.toNat : ℚ) = k := by
    have hi : zeroStart b * (n : ℤ) + 1 + (z.toNat : ℤ) = k := by
      rw [Int.toNat_of_nonneg hz]
      dsimp [z]
      ring
    exact_mod_cast hi
  simpa only [leftZeroBlock, rising, hshift] using
    (Finset.dvd_prod_of_mem (fun j : ℕ => X + C ((zeroStart b : ℚ)*n+1+j))
      (Finset.mem_range.mpr hj))

/-- The left staircase supplies five zero factors at every protected point. -/
theorem protected_fifth_power_dvd (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ 10*n) :
    (X + C (k : ℚ)) ^ 5 ∣ numerator n := by
  have hb (b : Fin 5) (_hb : b ∈ (Finset.univ : Finset (Fin 5))) :
      X + C (k : ℚ) ∣ leftZeroBlock n b * rightZeroBlock n b :=
    dvd_mul_of_dvd_left (left_block_linear_factor n k b hk hkn) _
  have hp := Finset.prod_dvd_prod_of_dvd (s := (Finset.univ : Finset (Fin 5)))
    (fun _ => X + C (k : ℚ)) _ hb
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  exact dvd_mul_of_dvd_right hp _

theorem protected_numerator_derivatives (n k j : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ 10*n) (hj : j ≤ 4) :
    (Polynomial.derivative^[j] (numerator n)).eval (-(k : ℚ)) = 0 := by
  have hd := pow_sub_dvd_iterate_derivative_of_pow_dvd j (protected_fifth_power_dvd n k hk hkn)
  have hp : X + C (k : ℚ) ∣ (X + C (k : ℚ)) ^ (5-j) := dvd_pow_self _ (by omega)
  obtain ⟨q, hq⟩ := hp.trans hd
  rw [hq]
  simp

theorem protected_denominator_pos (n k : ℕ) (hkn : k ≤ 10*n) :
    0 < aeval (-(k : ℝ)) (denominator n) := by
  have h : (k : ℝ) ≤ 10 * (n : ℝ) := by exact_mod_cast hkn
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact kernel_denominator_eval_pos n _ (by linarith)

/-- All derivatives through order four of the actual real kernel vanish at the
protected integer points; the denominator there is strictly positive. -/
theorem protected_entry_derivatives (n i j k d : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ 10*n) (hd : d ≤ 4) :
    iteratedDeriv d (entryKernel n i j) (-(k : ℝ)) = 0 := by
  obtain ⟨Q, hQ⟩ := protected_fifth_power_dvd n k hk hkn
  let g : ℝ → ℝ := fun x =>
    aeval x (C (normalization n) * Q * kernelCenteredMultiplier n i j) /
      aeval x (denominator n)
  have he : kernelEntryReal n i j = fun x : ℝ => (x + k)^5 * g x := by
    funext x
    simp only [kernelEntryReal, kernelNumerator, kernelDenominator, kernelNormalization]
    rw [hQ]
    simp only [g, map_mul, map_pow,
      map_add, aeval_X, map_natCast]
    ring
  have hp : ContDiffAt ℝ d (fun x : ℝ => (x + k)^5) (-(k : ℝ)) :=
    ((contDiff_id.add contDiff_const).pow _).contDiffAt
  have hg : ContDiffAt ℝ d g (-(k : ℝ)) :=
    ((C (normalization n) * Q * kernelCenteredMultiplier n i j).contDiff_aeval _).contDiffAt.div
      ((denominator n).contDiff_aeval _).contDiffAt (protected_denominator_pos n k hkn).ne'
  rw [← kernelEntryReal_eq, he, iteratedDeriv_fun_mul hp hg]
  apply Finset.sum_eq_zero
  intro a ha
  have ha' := Finset.mem_range.mp ha
  have hz : iteratedDeriv a (fun x : ℝ => (x + k)^5) (-(k : ℝ)) = 0 := by
    rw [iteratedDeriv_comp_add_const a (fun x : ℝ => x^5) (k : ℝ)]
    simp only [neg_add_cancel, iteratedDeriv_pow, zero_pow (by omega : 5 - a ≠ 0), mul_zero]
  rw [hz, mul_zero, zero_mul]

end OddZetaFour.G46


