import OddZetaFour.G46.Arithmetic.HighFoldedBlock
import OddZetaFour.G46.Arithmetic.FoldedContentBound
import OddZetaFour.G46.Arithmetic.LargePrimeTailRate

/-! Layer bounds for the actual G46 high-prime determinant. -/

noncomputable section

open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

/-- The actual high-prime resonance and the cost of each surviving jet. -/
def highSlotCost (n p : ℕ) (hp : 0 < p) (u : FoldedSlot n p hp) : ℤ :=
  let r := u.1.val
  let k := center n-r
  let t : ℤ := -(p : ℤ)-k
  if 0 < r ∧ p ≤ 31*n+r then
    -truncatedIsolatedSlot (poleOrder n k) (kernelEvalZeroCount n t) u.2.val
      0 (numeratorAliasCount n p t : ℤ)
  else 0

def highSlotLayer (n p : ℕ) (hp : 0 < p) (j : ℤ) : ℕ :=
  (univ.filter (fun u : FoldedSlot n p hp => j ≤ highSlotCost n p hp u)).card

def highObservedCost (n p : ℕ) (hp : 0 < p) : ℤ :=
  ∑ j ∈ Icc (1 : ℤ) 14, (min (fourRank n) (highSlotLayer n p hp j) : ℤ)

theorem highSlotCost_bounds (n p : ℕ) (hp : 0 < p) (u : FoldedSlot n p hp) :
    0 ≤ highSlotCost n p hp u ∧ highSlotCost n p hp u ≤ 14 := by
  have hm : poleOrder n (center n-u.1.val) ≤ 10 := by
    rw [← kernelPoleOrder_eq_poleOrder]
    exact kernel_pole_order_le _ _
  simp only [highSlotCost, truncatedIsolatedSlot]
  split_ifs <;> omega

theorem highObservedCost_nonnegative (n p : ℕ) (hp : 0 < p) :
    0 ≤ highObservedCost n p hp := by
  unfold highObservedCost
  positivity

theorem fiberDegree_high_of_large_radius (n p : ℕ) (hp : 0 < p) (hpL : 46*n < p)
    (r : Fin (p/2+1)) (hr : 23*n < r.val) : fiberDegree n p hp r = 0 := by
  have he : poleFiber n p hp r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hm, hk'⟩ := (mem_poleFiber_high_iff n p hp hpL r k).mp hk
    have hb := kernel_pole_address_bounds n k hm
    unfold Padic.unsignedPoleRadius center at hk'
    omega
  rw [fiberDegree_eq_sum, fiberSquaredRadii, he, Finset.image_empty, Finset.sum_empty]

/-- A block on a high fiber is bounded by the half-sum of the two costs. -/
theorem highBlock_cost_bound (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hn : 0 < n) (hpL : 46*n < p) (r : Fin (p/2+1))
    (a b : Fin (fiberDegree n p hp r)) :
    GaussAtLeast p (-((highSlotCost n p hp ⟨r,a⟩ : ℤ) : ℚ)/2 -
        ((highSlotCost n p hp ⟨r,b⟩ : ℤ) : ℚ)/2)
      (foldedMomentBlockAt n p hp (highFiberShift p) r a b) := by
  have hr : r.val ≤ 23*n := by
    by_contra! h
    have hz := fiberDegree_high_of_large_radius n p hp hpL r h
    have ha := a.isLt
    omega
  by_cases h0 : r.val = 0
  · simpa [highSlotCost,h0] using high_foldedMomentBlock_center_integral n p hp hn hpL r h0 a b
  have hrpos : 0 < r.val := by omega
  by_cases ht : p ≤ 31 * n + r.val
  · let k := center n-r.val
    let t : ℤ := -(p : ℤ)-k
    let z : ℤ := numeratorAliasCount n p t
    let s := fun j => truncatedIsolatedSlot (poleOrder n k) (kernelEvalZeroCount n t) j 0 z
    have hs := high_foldedMomentBlock_slot_bound n p hp hn hpL r hr hrpos a b
    dsimp only at hs
    change GaussAtLeast p (((s a.val+s b.val : ℤ) : ℚ)/2) _ at hs
    simp only [highSlotCost,hrpos,ht,and_self,if_true,Int.cast_neg,neg_neg]
    convert hs using 1 <;> push_cast <;> ring
  · simpa [highSlotCost,ht] using high_foldedMomentBlock_tail_integral n p hp hn hpL
      r hr hrpos a b (Or.inl ht)

/-- All minors select at most the rank from each of the fourteen layers. -/
theorem Hpow_gaussAtLeast_highObserved (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hn : 0 < n) (hpL : 46*n < p) :
    GaussAtLeast p (-(highObservedCost n p hp : ℚ)) (Hpow n).det := by
  classical
  let m := Fintype.card (FoldedSlot n p hp)
  let e : Fin m ≃ FoldedSlot n p hp := (Fintype.equivFin _).symm
  let Y₀ := foldJetMatrixAt n p hp (highFiberShift p)
  let W₀ := Matrix.blockDiagonal' (foldedMomentBlockAt n p hp (highFiberShift p))
  let Y := Y₀.submatrix id e
  let W := W₀.submatrix e e
  let s : Fin m → ℚ := fun i => -(highSlotCost n p hp (e i) : ℚ)
  have hEq : Hpow n = Y.map MvPolynomial.C * W * (Y.map MvPolynomial.C).transpose := by
    change Hpow n = ((Y₀.map MvPolynomial.C).submatrix id e) * (W₀.submatrix e e) *
      ((Y₀.map MvPolynomial.C).transpose.submatrix e id)
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    exact Hpow_eq_foldJet_mul_blockDiagonalAt n p hp (highFiberShift p)
  have hblock (u v : FoldedSlot n p hp) :
      GaussAtLeast p ((-(highSlotCost n p hp u : ℚ)-(highSlotCost n p hp v : ℚ))/2)
        (W₀ u v) := by
    obtain ⟨r,a⟩ := u
    obtain ⟨r',b⟩ := v
    by_cases h : r = r'
    · subst r'
      rw [show (-(highSlotCost n p hp ⟨r,a⟩ : ℚ) -
        (highSlotCost n p hp ⟨r,b⟩ : ℚ))/2 =
        -(highSlotCost n p hp ⟨r,a⟩ : ℚ)/2 -
        (highSlotCost n p hp ⟨r,b⟩ : ℚ)/2 by ring]
      simpa only [W₀, Matrix.blockDiagonal'_apply_eq] using highBlock_cost_bound n p hp hn hpL r a b
    · simp only [W₀, Matrix.blockDiagonal'_apply_ne (foldedMomentBlockAt n p hp (highFiberShift p)) a b h]
      exact gaussAtLeast_zero _ _
  have hY (i : Fin (fourRank n)) (j : Fin m) : RatValAtLeast p 0 (Y i j) :=
    foldJetMatrixAt_integral n p hp (highFiberShift p) i (e j)
  rw [hEq]
  apply gaussAtLeast_signedCauchyBinet Y W s _ (fun i j => by
    simpa only [s, W, Matrix.submatrix_apply, sub_eq_add_neg] using hblock (e i) (e j)) hY
  intro I hI
  let A := I.map e.toEmbedding
  have hc : A.card ≤ fourRank n := by simpa [A] using hI.le
  have hs := sum_subset_le_layer_cap (univ : Finset (FoldedSlot n p hp)) A
    (subset_univ A) (fourRank n) hc (highSlotCost n p hp)
    (fun u _ => (highSlotCost_bounds n p hp u).2.trans (by norm_num))
  obtain he : ∑ j ∈ Icc (1 : ℤ) 18, (min (fourRank n) (highSlotLayer n p hp j) : ℤ) =
        highObservedCost n p hp := by
    symm
    unfold highObservedCost
    apply sum_subset (Icc_subset_Icc_right (by norm_num))
    intro j hj hn'
    have hj' : 14 < j := by
      have hleft := (mem_Icc.mp hj).1
      by_contra! h
      exact hn' (mem_Icc.mpr ⟨hleft,h⟩)
    have he : (univ.filter (fun u : FoldedSlot n p hp => j ≤ highSlotCost n p hp u)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hh := (mem_filter.mp hu).2
      have hh' := (highSlotCost_bounds n p hp u).2
      omega
    simp [highSlotLayer,he]
  change (∑ x ∈ A, highSlotCost n p hp x) ≤
    ∑ j ∈ Icc (1 : ℤ) 18, (min (fourRank n) (highSlotLayer n p hp j) : ℤ) at hs
  rw [he] at hs
  have hs' : (∑ i ∈ I, highSlotCost n p hp (e i)) ≤ highObservedCost n p hp := by
    rw [show (∑ i ∈ I, highSlotCost n p hp (e i)) = ∑ x ∈ A, highSlotCost n p hp x by
      simpa [A] using (sum_map I e.toEmbedding (highSlotCost n p hp)).symm]
    exact hs
  simp only [s, sum_neg_distrib, ← Int.cast_sum]
  apply neg_le_neg
  exact_mod_cast hs'

/-- Actual signed one-prime cost bounded by the clipped histogram and the
three exact factorial layers. -/
theorem signedPrimeExponent_le_highObserved (n p : ℕ) [Fact p.Prime]
    (hn : 0 < n) (hpL : 46*n < p) :
    signedPrimeExponent n p ≤ (highObservedCost n p (Fact.out : p.Prime).pos : ℝ) +
      (n : ℝ) * factorialTailWeight ((p : ℝ)/n) := by
  let L := highObservedCost n p (Fact.out : p.Prime).pos
  have hb := basisFactor_padicValRat n p (by omega)
  have hb0 : padicValRat p (basisFactor n) ≤ 0 := by
    rw [hb]
    exact neg_nonpos.mpr (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by positivity))
  have hL : 0 ≤ (L : ℚ) := by exact_mod_cast highObservedCost_nonnegative n p _
  have hb0' : (padicValRat p (basisFactor n) : ℚ) ≤ 0 := by exact_mod_cast hb0
  have hC := content_ratVal_ge_of_Hpow_min_zero n p
    (Hpow_gaussAtLeast_highObserved n p (Fact.out : p.Prime).pos hn hpL)
  change min 0 ((padicValRat p (basisFactor n) : ℚ) + -(L : ℚ)) ≤
    (padicValRat p (content n) : ℚ) at hC
  have hle : (padicValRat p (basisFactor n) : ℝ) - (L : ℝ) ≤
      (padicValRat p (content n) : ℝ) := by
    rw [min_eq_right (by linarith)] at hC
    exact_mod_cast (show (padicValRat p (basisFactor n) : ℚ) - (L : ℚ) ≤
      (padicValRat p (content n) : ℚ) by linarith only [hC])
  have hs : 140*n ≤ p*p := by
    have hmul := Nat.mul_le_mul hpL.le hpL.le
    have hn2 := Nat.le_mul_self n
    calc
      140*n ≤ 2116*n := by omega
      _ ≤ 2116*(n*n) := Nat.mul_le_mul_left _ hn2
      _ = (46*n)*(46*n) := by ring
      _ ≤ p*p := hmul
  have hNat := factorial_basis_cost_le n p hpL hs
  have hR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfactor : -(padicValRat p (basisFactor n) : ℝ) ≤
      (n : ℝ) * factorialTailWeight ((p : ℝ) / n) := by
    calc
      _ = 2 * (∑ i ∈ range (70*n), (padicValNat p (2*i).factorial : ℝ)) := by
        rw [hb]
        push_cast
        simp only [← padicValRat_of_nat, Int.cast_natCast]
        ring
      _ ≤ ∑ j ∈ range 3, ((140*n-(j+1)*p : ℕ) : ℝ) := by exact_mod_cast hNat
      _ = (n : ℝ) * factorialTailWeight ((p : ℝ) / n) := by
        unfold factorialTailWeight
        rw [mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : (j+1)*p ≤ 140*n
        · have h : (j+1 : ℕ) * (p : ℝ) ≤ 140*(n : ℝ) := by exact_mod_cast hj
          have h' : (j+1 : ℕ) * ((p : ℝ)/n) ≤ 140 := by
            rw [← mul_div_assoc]
            exact (div_le_iff₀ hR).mpr h
          rw [Nat.cast_sub hj, max_eq_right (sub_nonneg.mpr h')]
          push_cast
          field_simp [hR.ne']
        · have hnj : 140*n ≤ (j+1)*p := Nat.le_of_not_ge hj
          have h : 140*(n : ℝ) ≤ (j+1 : ℕ) * (p : ℝ) := by exact_mod_cast hnj
          have h' : 140 ≤ (j+1 : ℕ) * ((p : ℝ)/n) := by
            rw [← mul_div_assoc]
            exact (le_div_iff₀ hR).mpr h
          rw [Nat.sub_eq_zero_of_le hnj, max_eq_left (sub_nonpos.mpr h'), Nat.cast_zero, mul_zero]
  unfold signedPrimeExponent
  have : -(padicValRat p (content n) : ℝ) ≤ (L : ℝ) + (n : ℝ)*factorialTailWeight ((p : ℝ)/n) :=
    by linarith only [hle,hfactor]
  exact this

end OddZetaFour.G46.Arithmetic

