import OddZetaFour.G46.Arithmetic.HighHasseCut
import OddZetaFour.G46.Arithmetic.HighFibers

/-! Apply the high-band truncation to the actual folded polynomial matrix. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic

/-- The integer center of the shifted square-variable basis in a high-band fiber. -/
def highFiberShift (p : ℕ) (r : Fin (p/2+1)) : ℤ := ((r.val : ℤ)-p)^2

private theorem high_fiberBasis_comp {n p : ℕ} {hp : 0 < p}
    (r : Fin (p/2+1)) (a : Fin (fiberDegree n p hp r)) :
    (fiberBasisAt (hp := hp) r (highFiberShift p r) a).comp (X^2) =
      highNodeTest p r.val a.val := by
  simp [fiberBasisAt, highNodeTest, highFiberShift, pow_comp, sub_comp]

private theorem highNodeTest_integral (p r a : ℕ) [Fact p.Prime] :
    PolyInSubring (sixGateIntegralRing p) (highNodeTest p r a) := by
  let S := sixGateIntegralRing p
  unfold highNodeTest
  exact polyInSubring_pow (polyInSubring_sub (polyInSubring_pow polyInSubring_X 2)
    (polyInSubring_C (S.pow_mem (S.sub_mem (natCast_mem S r) (natCast_mem S p)) 2))) _

private theorem gauss_sum_two (p : ℕ) [Fact p.Prime] {q : ℚ} (F G : FourPolynomial)
    (hF : GaussAtLeast p q F) (hG : GaussAtLeast p q G) : GaussAtLeast p q (F+G) := by
  intro m
  rw [AddMonoidAlgebra.coeff_add]
  exact ratValAtLeast_add (hF m) (hG m)

private theorem highFoldedBlock_pole_pair (n p : ℕ) (hp : 0 < p)
    (hpL : 46*n < p) (r : Fin (p/2+1)) (hr : r.val ≤ 23*n)
    (hr₀ : 0 < r.val) (a b : Fin (fiberDegree n p hp r)) :
    let f := highNodeTest p r.val a.val
    let g := highNodeTest p r.val b.val
    let k := center n-r.val
    let l := center n+r.val
    foldedMomentBlockAt n p hp (highFiberShift p) r a b =
      (∑ ℓ ∈ Icc 1 (poleOrder n k), Padic.poleMomentTerm n f g k ℓ) +
      (∑ ℓ ∈ Icc 1 (poleOrder n l), Padic.poleMomentTerm n f g l ℓ) := by
  let f := highNodeTest p r.val a.val
  let g := highNodeTest p r.val b.val
  let k := center n-r.val
  let l := center n+r.val
  have hkl : k ≠ l := by unfold k l center; omega
  have he (j ℓ : ℕ) : Padic.poleMomentTerm n (f*g) 1 j ℓ =
      Padic.poleMomentTerm n f g j ℓ := by
    simp [Padic.poleMomentTerm, localPrincipal]
  dsimp only
  change (∑ j ∈ poleFiber n p hp r, ∑ ℓ ∈ Icc 1 (poleOrder n j),
    Padic.poleMomentTerm n
      (((fiberBasisAt (hp := hp) r (highFiberShift p r) a) *
        (fiberBasisAt (hp := hp) r (highFiberShift p r) b)).comp (X^2)) 1 j ℓ) = _
  simp only [mul_comp, high_fiberBasis_comp]
  change (∑ j ∈ poleFiber n p hp r, ∑ ℓ ∈ Icc 1 (poleOrder n j),
    Padic.poleMomentTerm n (f*g) 1 j ℓ) = _
  simp_rw [he]
  rw [high_poleFiber_pair n p hp hpL r hr]
  change (∑ j ∈ insert k {l}, ∑ ℓ ∈ Icc 1 (poleOrder n j),
    Padic.poleMomentTerm n f g j ℓ) = _
  rw [Finset.sum_insert (by simpa only [mem_singleton] using hkl), Finset.sum_singleton]

/-- Outside the resonance, or above its head cutoff, the actual folded
block entry is integral in all five affine coordinates. -/
theorem high_foldedMomentBlock_tail_integral (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hn : 0 < n) (hpL : 46*n < p) (r : Fin (p/2+1)) (hr : r.val ≤ 23*n)
    (hr₀ : 0 < r.val) (a b : Fin (fiberDegree n p hp r))
    (hcut : ¬p ≤ 31*n+r.val ∨
      5-kernelEvalZeroCount n (-(p : ℤ)-(center n-r.val : ℕ)) ≤ a.val+b.val) :
    GaussAtLeast p 0 (foldedMomentBlockAt n p hp (highFiberShift p) r a b) := by
  let f := highNodeTest p r.val a.val
  let g := highNodeTest p r.val b.val
  let k := center n-r.val
  let l := center n+r.val
  have hkm : k ∈ kernelPoleSet n := by
    rw [Padic.mem_kernelPoleSet_iff]
    unfold k center
    omega
  have hlm : l ∈ kernelPoleSet n := by
    rw [Padic.mem_kernelPoleSet_iff]
    unfold l center
    omega
  rw [highFoldedBlock_pole_pair n p hp hpL r hr hr₀ a b, high_pair_harmonic_split n p r.val hpL hr f g]
  have hf := highNodeTest_integral p r.val a.val
  have hg := highNodeTest_integral p r.val b.val
  apply gauss_sum_two
  · exact gauss_sum_two p _ _
      (high_regularPoleBlock_gauss n p k hn hpL hkm f g hf hg)
      (high_regularPoleBlock_gauss n p l hn hpL hlm f g hf hg)
  · split_ifs with hres
    · obtain hhead := hcut.resolve_left (not_not.mpr hres)
      apply gaussAtLeast_C
      exact (ratValAtLeast_intCast_iff (a := 0)).mpr
        (high_singular_tail_integral n p r.val a.val b.val hn hpL hr hkm hhead)
    · exact gaussAtLeast_zero _ _


/-- In the lifted square basis, each actual high-band block entry obeys
the half-sum of its two signed slot weights. -/
theorem high_foldedMomentBlock_slot_bound (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hn : 0 < n) (hpL : 46*n < p) (r : Fin (p/2+1)) (hr : r.val ≤ 23*n)
    (hr₀ : 0 < r.val) (a b : Fin (fiberDegree n p hp r)) :
    let k := center n-r.val
    let t : ℤ := -(p : ℤ)-k
    let s := truncatedIsolatedSlot (poleOrder n k) (kernelEvalZeroCount n t)
    let z := (numeratorAliasCount n p t : ℤ)
    GaussAtLeast p ((((s a.val 0 z+s b.val 0 z : ℤ)) : ℚ)/2)
      (foldedMomentBlockAt n p hp (highFiberShift p) r a b) := by
  let f := highNodeTest p r.val a.val
  let g := highNodeTest p r.val b.val
  let k := center n-r.val
  let l := center n+r.val
  let t : ℤ := -(p : ℤ)-k
  let z := (numeratorAliasCount n p t : ℤ)
  let s : ℕ → ℤ := fun a => truncatedIsolatedSlot (poleOrder n k) (kernelEvalZeroCount n t) a 0 z
  let q : ℚ := ((s a.val+s b.val : ℤ) : ℚ)/2
  have hkm : k ∈ kernelPoleSet n := by
    rw [Padic.mem_kernelPoleSet_iff]
    unfold k center
    omega
  have hlm : l ∈ kernelPoleSet n := by
    rw [Padic.mem_kernelPoleSet_iff]
    unfold l center
    omega
  have hs (j : ℕ) : s j ≤ 0 := by
    dsimp [s, truncatedIsolatedSlot]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hq : q ≤ 0 := by
    have hsum : s a.val+s b.val ≤ 0 := by linarith [hs a.val, hs b.val]
    have hsum' : ((s a.val+s b.val : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hsum
    dsimp [q]
    linarith
  change GaussAtLeast p q (foldedMomentBlockAt n p hp (highFiberShift p) r a b)
  rw [highFoldedBlock_pole_pair n p hp hpL r hr hr₀ a b,
    high_pair_harmonic_split n p r.val hpL hr f g]
  have hf := highNodeTest_integral p r.val a.val
  have hg := highNodeTest_integral p r.val b.val
  apply gauss_sum_two
  · exact gaussAtLeast_mono (gauss_sum_two p _ _
      (high_regularPoleBlock_gauss n p k hn hpL hkm f g hf hg)
      (high_regularPoleBlock_gauss n p l hn hpL hlm f g hf hg)) hq
  · split_ifs
    · apply gaussAtLeast_C
      rcases high_singular_slot_bound n p r.val a.val b.val hn hpL hr hkm with hzero | hval
      · exact Or.inl hzero
      · right
        have hcast : ((s a.val+s b.val : ℤ) : ℚ) ≤
            2*(padicValRat p (Padic.isolatedSingularMoment p n l f g) : ℚ) := by
          exact_mod_cast hval
        change q ≤ (padicValRat p (Padic.isolatedSingularMoment p n l f g) : ℚ)
        dsimp [q]
        linarith
    · exact gaussAtLeast_zero _ _


/-- The reflection-fixed radius has a singleton fiber and no singular
harmonic term in the high band. -/
theorem high_foldedMomentBlock_center_integral (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hn : 0 < n) (hpL : 46*n < p) (r : Fin (p/2+1)) (hr : r.val = 0)
    (a b : Fin (fiberDegree n p hp r)) :
    GaussAtLeast p 0 (foldedMomentBlockAt n p hp (highFiberShift p) r a b) := by
  let f := highNodeTest p r.val a.val
  let g := highNodeTest p r.val b.val
  let k := center n
  have hfiber : poleFiber n p hp r = {k} := by
    rw [high_poleFiber_pair n p hp hpL r (by omega), hr, Nat.sub_zero, Nat.add_zero]
    ext j
    simp [k]
  have he (j ℓ : ℕ) : Padic.poleMomentTerm n (f*g) 1 j ℓ =
      Padic.poleMomentTerm n f g j ℓ := by
    simp [Padic.poleMomentTerm, localPrincipal]
  have hfold : foldedMomentBlockAt n p hp (highFiberShift p) r a b =
      ∑ ℓ ∈ Icc 1 (poleOrder n k), Padic.poleMomentTerm n f g k ℓ := by
    change (∑ j ∈ poleFiber n p hp r, ∑ ℓ ∈ Icc 1 (poleOrder n j),
      Padic.poleMomentTerm n
        (((fiberBasisAt (hp := hp) r (highFiberShift p r) a) *
          (fiberBasisAt (hp := hp) r (highFiberShift p r) b)).comp (X^2)) 1 j ℓ) = _
    simp only [mul_comp, high_fiberBasis_comp]
    change (∑ j ∈ poleFiber n p hp r, ∑ ℓ ∈ Icc 1 (poleOrder n j),
      Padic.poleMomentTerm n (f*g) 1 j ℓ) = _
    rw [hfiber, Finset.sum_singleton]
    simp_rw [he]
  have hcut : ¬p ≤ k-10*n-1 := by unfold k center; omega
  have hkm : k ∈ kernelPoleSet n := by rw [Padic.mem_kernelPoleSet_iff]; unfold k center; omega
  rw [hfold, high_pole_harmonic_split n p, ite_eq_right hcut, add_zero]
  exact high_regularPoleBlock_gauss n p k hn hpL hkm f g
    (highNodeTest_integral p r.val a.val) (highNodeTest_integral p r.val b.val)


/-- The high-band translation preserves the square node modulo p. -/
theorem highFiberShift_mod (p : ℕ) (r : Fin (p/2+1)) :
    (p : ℤ) ∣ highFiberShift p r-(r.val : ℤ)^2 := by
  refine ⟨(p : ℤ)-2*(r.val : ℤ),?_⟩
  unfold highFiberShift
  ring

theorem fiberDegree_high (n p : ℕ) (hp : 0 < p) (hpL : 46*n < p)
    (r : Fin (p/2+1)) (hr : r.val ≤ 23*n) :
    fiberDegree n p hp r = poleOrder n (center n-r.val) := by
  have hl : Padic.unsignedPoleRadius n (center n-r.val) = r.val := by
    unfold Padic.unsignedPoleRadius center
    omega
  have hu : Padic.unsignedPoleRadius n (center n+r.val) = r.val := by
    unfold Padic.unsignedPoleRadius center
    omega
  rw [fiberDegree_eq_sum, fiberSquaredRadii, high_poleFiber_pair n p hp hpL r hr]
  simp [hl, hu]

end OddZetaFour.G46.Arithmetic
