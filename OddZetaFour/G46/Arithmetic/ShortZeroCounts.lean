import OddZetaFour.G46.Arithmetic.AliasCounts
import OddZetaFour.G46.Arithmetic.KernelTruncation
import OddZetaFour.G46.Arithmetic.LocalBounds

/-! The frozen short-window zero score is bounded by the actual number of
right-arm factors vanishing at the unique resonant lattice address. -/

noncomputable section
open Finset

namespace OddZetaFour.G46.Arithmetic

private def evalBandFlag (n : ℕ) (u : ℤ) (b : Fin 5) : ℤ :=
  if zeroRadiusLow b*n < u ∧ u < zeroRadiusHigh b*n then 1 else 0

theorem evalZeros_eq_sum_flags (n : ℕ) (u : ℤ) :
    Certificate.evalZeros u n = ∑ b : Fin 5, evalBandFlag n u b := by
  have hf :
      (∑ b : Fin 5, evalBandFlag n u b) =
        evalBandFlag n u 0 + (evalBandFlag n u 1 + (evalBandFlag n u 2 +
          (evalBandFlag n u 3 + evalBandFlag n u 4))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl
  rw [hf]
  unfold evalBandFlag
  change Certificate.evalZeros u n =
      (if 31*(n:ℤ) < u ∧ u < 41*(n:ℤ) then 1 else 0) +
      ((if 31*(n:ℤ) < u ∧ u < 42*(n:ℤ) then 1 else 0) +
      ((if 31*(n:ℤ) < u ∧ u < 43*(n:ℤ) then 1 else 0) +
      ((if 30*(n:ℤ) < u ∧ u < 44*(n:ℤ) then 1 else 0) +
       (if 29*(n:ℤ) < u ∧ u < 45*(n:ℤ) then 1 else 0))))
  simp only [Certificate.evalZeros, Certificate.zeroBands, List.foldl_cons,
    List.foldl_nil, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> omega

private theorem evalBandFlag_le_actual_right_count (n p r : ℕ)
    (hr : r ≤ center n) (hrp : r ≤ p) (b : Fin 5) :
    evalBandFlag n ((p-r : ℕ) : ℤ) b ≤
      (cutZeroCount (range (zeroLength b*n))
        (rightFactorConstant n b (-(p : ℤ)-(center n-r : ℕ))) : ℤ) := by
  unfold evalBandFlag
  split_ifs with h
  · let u : ℤ := (p-r : ℕ)
    let j : ℤ := u-zeroRadiusLow b*n-1
    have hj₀ : 0 ≤ j := by unfold j u; omega
    have hjc : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj₀
    have hjrange : j.toNat < zeroLength b*n := by
      have hLt : (j.toNat : ℤ) < ((zeroLength b*n : ℕ) : ℤ) := by
        rw [hjc, Nat.cast_mul, zeroLength_eq_radii]
        have hhi : u < zeroRadiusHigh b*n := h.2
        unfold j
        linarith
      exact_mod_cast hLt
    have hvanish :
        rightFactorConstant n b (-(p : ℤ)-(center n-r : ℕ)) j.toNat = 0 := by
      unfold rightFactorConstant rightStartAddress
      rw [hjc, Nat.cast_sub hr]
      unfold j u zeroRadiusLow
      rw [Nat.cast_sub hrp]
      have hc : (center n : ℤ) = 41*(n : ℤ)+1 := by simp [center]
      rw [hc]
      ring
    have hc : 1 ≤ cutZeroCount (range (zeroLength b*n))
        (rightFactorConstant n b (-(p : ℤ)-(center n-r : ℕ))) :=
      Finset.card_pos.mpr ⟨j.toNat, mem_filter.mpr ⟨mem_range.mpr hjrange,hvanish⟩⟩
    exact_mod_cast hc
  · exact Int.natCast_nonneg _

theorem evalZeros_le_kernelEvalZeroCount (n p r : ℕ) (hr : r ≤ center n) (hrp : r ≤ p) :
    Certificate.evalZeros ((p-r : ℕ) : ℤ) n ≤
      (kernelEvalZeroCount n (-(p : ℤ)-(center n-r : ℕ)) : ℤ) := by
  rw [evalZeros_eq_sum_flags]
  unfold kernelEvalZeroCount
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro b _
  exact (evalBandFlag_le_actual_right_count n p r hr hrp b).trans (by push_cast; omega)

theorem truncatedIsolatedSlot_mono_zeros (m e e' a : ℕ) (β z z' : ℤ)
    (he : e ≤ e') (hz : z ≤ z') :
    truncatedIsolatedSlot m e a β z ≤ truncatedIsolatedSlot m e' a β z' := by
  unfold truncatedIsolatedSlot
  split_ifs with h h'
  · apply min_le_min le_rfl
    omega
  · exact min_le_left _ _
  · omega
  · exact le_rfl

end OddZetaFour.G46.Arithmetic
