import OddZetaFour.G46.Arithmetic.IsolatedReflectedTrim
import OddZetaFour.G46.Arithmetic.HighFoldedBlock
import OddZetaFour.G46.Arithmetic.RegularFoldedSlots
import OddZetaFour.G46.Arithmetic.ShortIsolatedFibers

/-! Actual folded isolated blocks with a nonzero arithmetic normalization floor. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem lifted_fiberBasis_comp {n p : ℕ} {hp : 0 < p}
    (r : Fin (p/2+1)) (a : Fin (fiberDegree n p hp r)) :
    (fiberBasisAt (hp := hp) r (highFiberShift p r) a).comp (X^2) =
      highNodeTest p r.val a.val := by
  simp [fiberBasisAt, highNodeTest, highFiberShift, pow_comp, sub_comp]

private theorem gauss_add_same (p : ℕ) [Fact p.Prime] {q : ℚ} (F G : FourPolynomial)
    (hF : GaussAtLeast p q F) (hG : GaussAtLeast p q G) : GaussAtLeast p q (F+G) := by
  intro m
  rw [AddMonoidAlgebra.coeff_add]
  exact ratValAtLeast_add (hF m) (hG m)

private theorem lifted_regularBlock_gauss_beta (n p k r a b : ℕ) [Fact p.Prime]
    (hk : k ∈ kernelPoleSet n) (hsq : 46*n < p^2) (hm : k-10*n-1 < 2*p)
    (hsep : ∀ u ∈ (kernelPoleSet n).erase k, ¬ (p : ℤ) ∣ (u : ℤ)-k) :
    GaussAtLeast p ((padicValRat p (normalization n) : ℤ) : ℚ)
      (highRegularPoleBlock n p k (highNodeTest p r a) (highNodeTest p r b)) := by
  let S := sixGateIntegralRing p
  let q : ℤ := ((r : ℤ)-p)^2
  let f := highNodeTest p r a
  let g := highNodeTest p r b
  have mem_val (z : ℚ) (hz : z ∈ S) : RatValAtLeast p 0 z :=
    Or.inr (by exact_mod_cast (sixGateIntegralRing_mem_iff p z).mp hz)
  have hfg : f*g = (((X-C (q : ℚ))^(a+b)).comp (X^2)) := by
    simp only [f,g,highNodeTest,mul_comp,pow_comp,sub_comp,X_comp,C_comp,q,Int.cast_pow,
      Int.cast_sub,Int.cast_natCast, pow_add]
  unfold highRegularPoleBlock
  apply gaussAtLeast_sum
  intro ℓ _
  have he : localPrincipal n k ℓ f g =
      localPrincipal n k ℓ (((X-C (q : ℚ))^(a+b)).comp (X^2)) 1 := by
    simp only [localPrincipal, mul_one, hfg]
  have hv : ValAtLeast p (padicValRat p (normalization n)) (localPrincipal n k ℓ f g) := by
    rw [he]
    exact principal_squareJet_regular_baseline n p k ℓ (a+b) hk hsq
      (cofactorAliasMultiplicity_zero_of_separated n p k hsep) q
  have hc := ratValAtLeast_intCast_iff.mpr (by
    simpa only [zero_add] using valAtLeast_mul (valAtLeast_natCast p ((ℓ+3).choose 4)) hv :
    ValAtLeast p (padicValRat p (normalization n)) (((ℓ+3).choose 4 : ℚ)*localPrincipal n k ℓ f g))
  have hh : harmonicRegularPart p (ℓ+4) (k-10*n-1) ∈ S :=
    harmonicRegularPart_mem p _ _ hm
  have hz : GaussAtLeast p 0 (zetaSymbol ℓ-MvPolynomial.C
      (harmonicRegularPart p (ℓ+4) (k-10*n-1))) := by
    unfold zetaSymbol
    rw [sub_eq_add_neg, ← map_neg]
    have h := gaussAtLeast_affine (p := p) (a := 0) (σ := Fin 4)
      (fun i => if ℓ = 3+2*i.val then 1 else 0) (mem_val _ (S.neg_mem hh))
      (fun i => by
        split_ifs
        · exact mem_val _ S.one_mem
        · exact mem_val _ S.zero_mem)
    simpa only [apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul, add_comm] using h
  simpa only [add_zero] using gaussAtLeast_mul (gaussAtLeast_C hc) hz

private theorem liftedFoldedBlock_pole_pair (n p : ℕ) (hp : 0 < p)
    (r : Fin (p/2+1)) (hr : r.val ≤ 23*n) (hr₀ : 0 < r.val)
    (hfiber : poleFiber n p hp r = {center n-r.val, center n+r.val})
    (a b : Fin (fiberDegree n p hp r)) :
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
  simp only [mul_comp, lifted_fiberBasis_comp]
  change (∑ j ∈ poleFiber n p hp r, ∑ ℓ ∈ Icc 1 (poleOrder n j),
    Padic.poleMomentTerm n (f*g) 1 j ℓ) = _
  simp_rw [he]
  rw [hfiber]
  change (∑ j ∈ insert k {l}, ∑ ℓ ∈ Icc 1 (poleOrder n j),
    Padic.poleMomentTerm n f g j ℓ) = _
  rw [Finset.sum_insert (by simpa only [mem_singleton] using hkl), Finset.sum_singleton]

/-- The lifted-square block for a residue-separated short-window pair.
All five affine coordinates obey the actual normalization and head floor. -/
theorem isolated_short_foldedMomentBlock_slot_bound (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hp31 : 31*n < p) (hsq : 46*n < p^2) (r : Fin (p/2+1))
    (hr : r.val ≤ 23*n) (hr₀ : 0 < r.val)
    (hfiber : poleFiber n p hp r = {center n-r.val, center n+r.val})
    (hsepk : ∀ u ∈ (kernelPoleSet n).erase (center n-r.val), ¬ (p : ℤ) ∣ (u : ℤ)-(center n-r.val : ℕ))
    (hsepl : ∀ u ∈ (kernelPoleSet n).erase (center n+r.val), ¬ (p : ℤ) ∣ (u : ℤ)-(center n+r.val : ℕ))
    (a b : Fin (fiberDegree n p hp r)) :
    let β := padicValRat p (normalization n)
    let k := center n-r.val
    let t : ℤ := -(p : ℤ)-k
    let s := truncatedIsolatedSlot (poleOrder n k) (kernelEvalZeroCount n t)
    let z := (numeratorAliasCount n p t : ℤ)
    GaussAtLeast p (((s a.val β z+s b.val β z : ℤ) : ℚ)/2)
      (foldedMomentBlockAt n p hp (highFiberShift p) r a b) := by
  let f := highNodeTest p r.val a.val
  let g := highNodeTest p r.val b.val
  let k := center n-r.val
  let l := center n+r.val
  let t : ℤ := -(p : ℤ)-k
  let β := padicValRat p (normalization n)
  let z := (numeratorAliasCount n p t : ℤ)
  let s : ℕ → ℤ := fun a => truncatedIsolatedSlot (poleOrder n k) (kernelEvalZeroCount n t) a β z
  let q : ℚ := ((s a.val+s b.val : ℤ) : ℚ)/2
  have hkm : k ∈ kernelPoleSet n := by
    rw [Padic.mem_kernelPoleSet_iff]
    unfold k center
    omega
  have hlm : l ∈ kernelPoleSet n := by
    rw [Padic.mem_kernelPoleSet_iff]
    unfold l center
    omega
  have hkcut : k-10*n-1 < p := by unfold k center; omega
  have hlcut : l-10*n-1 < 2*p := by unfold l center; omega
  have hs (j : ℕ) : s j ≤ β := by
    dsimp [s, truncatedIsolatedSlot]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hq : q ≤ (β : ℚ) := by
    have hs' : s a.val+s b.val ≤ 2*β := by linarith [hs a.val, hs b.val]
    have hcast : ((s a.val+s b.val : ℤ) : ℚ) ≤ 2*(β : ℚ) := by exact_mod_cast hs'
    dsimp [q]
    linarith
  change GaussAtLeast p q (foldedMomentBlockAt n p hp (highFiberShift p) r a b)
  rw [liftedFoldedBlock_pole_pair n p hp r hr hr₀ hfiber a b]
  change GaussAtLeast p q (_ + (∑ ℓ ∈ Icc 1 (poleOrder n l), Padic.poleMomentTerm n f g l ℓ))
  rw [high_pole_harmonic_split n p k, high_pole_harmonic_split n p l,
    ite_eq_right (not_le_of_gt hkcut), add_zero, ← add_assoc]
  apply gauss_add_same
  · exact gaussAtLeast_mono (gauss_add_same p _ _
      (lifted_regularBlock_gauss_beta n p k _ _ _ hkm hsq (by omega) hsepk)
      (lifted_regularBlock_gauss_beta n p l _ _ _ hlm hsq hlcut hsepl)) hq
  · split_ifs
    · apply gaussAtLeast_C
      rcases isolated_reflected_singular_slot_bound n p r.val a.val b.val hr hkm hsepk with hzero | hval
      · exact Or.inl hzero
      · right
        have hcast : ((s a.val+s b.val : ℤ) : ℚ) ≤
            2*(padicValRat p (Padic.isolatedSingularMoment p n l f g) : ℚ) := by
          exact_mod_cast hval
        change q ≤ (padicValRat p (Padic.isolatedSingularMoment p n l f g) : ℚ)
        dsimp [q]
        linarith
    · exact gaussAtLeast_zero _ _

/-- An isolated waveform in the short band can use the actual lifted
head estimate whenever its complementary radius is outside the pole support. -/
theorem short_foldedMomentBlock_slot_bound_of_isolated (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hp31 : 31*n < p) (hsq : 46*n < p^2) (r : Fin (p/2+1))
    (hr : r.val ≤ 23*n) (hr₀ : 0 < r.val) (hsep : 23*n < p-r.val)
    (a b : Fin (fiberDegree n p hp r)) :
    let β := padicValRat p (normalization n)
    let k := center n-r.val
    let t : ℤ := -(p : ℤ)-k
    let s := truncatedIsolatedSlot (poleOrder n k) (kernelEvalZeroCount n t)
    let z := (numeratorAliasCount n p t : ℤ)
    GaussAtLeast p (((s a.val β z+s b.val β z : ℤ) : ℚ)/2)
      (foldedMomentBlockAt n p hp (highFiberShift p) r a b) :=
  isolated_short_foldedMomentBlock_slot_bound n p hp hp31 hsq r hr hr₀
    (short_poleFiber_pair_of_isolated n p hp r hr hsep)
    (short_pole_separated_of_isolated n p _ r.val hr hsep (Or.inl rfl))
    (short_pole_separated_of_isolated n p _ r.val hr hsep (Or.inr rfl)) a b


end OddZetaFour.G46.Arithmetic

