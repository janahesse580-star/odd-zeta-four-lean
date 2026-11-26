import OddZetaFour.G46.Arithmetic.Normalization
import OddZetaFour.G46.Arithmetic.SignedCauchyBinet
import OddZetaFour.G46.Padic.Stage2B.Isolated
import OddZetaFour.G46.Padic.Stage2B.PairHarmonic

/-! The actual high-band harmonic split for isolated G46 poles. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic

def highRegularPoleBlock (n p k : ℕ) (f g : ℚ[X]) : FourPolynomial :=
  ∑ ℓ ∈ Icc 1 (poleOrder n k),
    MvPolynomial.C (((ℓ+3).choose 4 : ℚ)*localPrincipal n k ℓ f g) *
      (zetaSymbol ℓ-MvPolynomial.C (harmonicRegularPart p (ℓ+4) (k-10*n-1)))

theorem high_pole_harmonic_split (n p k : ℕ) [Fact p.Prime] (f g : ℚ[X]) :
    (∑ ℓ ∈ Icc 1 (poleOrder n k), Padic.poleMomentTerm n f g k ℓ) =
      highRegularPoleBlock n p k f g +
        if p ≤ k-10*n-1 then MvPolynomial.C (Padic.isolatedSingularMoment p n k f g) else 0 := by
  let m := k-10*n-1
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let c : ℕ → ℚ := fun ℓ => ((ℓ+3).choose 4 : ℚ)*localPrincipal n k ℓ f g
  have hs : (if p ≤ m then (MvPolynomial.C (Padic.isolatedSingularMoment p n k f g) : FourPolynomial) else 0) =
      ∑ ℓ ∈ Icc 1 (poleOrder n k),
        if p ≤ m then MvPolynomial.C (-(c ℓ*(1/(p : ℚ)^(ℓ+4)))) else 0 := by
    by_cases h : p ≤ m
    · simp only [h, ite_true, Padic.isolatedSingularMoment, c]
      rw [← Finset.sum_neg_distrib, map_sum]
    · simp [h]
  change _ = highRegularPoleBlock n p k f g + (if p ≤ m then _ else _)
  rw [hs, highRegularPoleBlock, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ℓ _
  simp only [Padic.poleMomentTerm]
  rw [Padic.lowerHarmonic_eq_harmonicCutoff, harmonicCutoff_split_at_prime p _ _ hp]
  change MvPolynomial.C (c ℓ)*(zetaSymbol ℓ-MvPolynomial.C
    ((if p ≤ m then 1/(p : ℚ)^(ℓ+4) else 0)+harmonicRegularPart p (ℓ+4) m)) = _
  split_ifs <;> simp only [m, c, map_add, map_neg, map_mul, zero_add, add_zero] <;> ring

/-- Above 46n the lower-address pole contributes no singular term. The
upper-address pole contributes precisely on radii with p ≤ 31n+r. -/
theorem high_pair_harmonic_split (n p r : ℕ) [Fact p.Prime]
    (hp : 46*n < p) (hr : r ≤ 23*n) (f g : ℚ[X]) :
    (∑ ℓ ∈ Icc 1 (poleOrder n (center n-r)),
        Padic.poleMomentTerm n f g (center n-r) ℓ) +
      (∑ ℓ ∈ Icc 1 (poleOrder n (center n+r)),
        Padic.poleMomentTerm n f g (center n+r) ℓ) =
      highRegularPoleBlock n p (center n-r) f g +
      highRegularPoleBlock n p (center n+r) f g +
        if p ≤ 31*n+r then MvPolynomial.C
          (Padic.isolatedSingularMoment p n (center n+r) f g) else 0 := by
  have hl : ¬p ≤ center n-r-10*n-1 := by unfold center; omega
  have hu : center n+r-10*n-1 = 31*n+r := by unfold center; omega
  rw [high_pole_harmonic_split n p, high_pole_harmonic_split n p, ite_eq_right hl, add_zero, hu,
    add_assoc]

theorem normalization_high_band_val (n p : ℕ) [Fact p.Prime]
    (hn : 0 < n) (hp : 46*n < p) : padicValRat p (normalization n) = 0 := by
  have hpn : p ≤ p^2 := by nlinarith [(Fact.out : p.Prime).two_le]
  rw [normalization_first_layer n p (by omega) (lt_of_lt_of_le hp hpn)]
  have hD (b : Fin 10) : (46-2*offsets b)*n/p = 0 :=
    Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.sub_le _ _)) hp)
  have hZ (b : Fin 5) : zeroLength b*n/p = 0 := by
    apply Nat.div_eq_of_lt
    have hlen : zeroLength b ≤ 16 := by
      rw [Padic.zone_zeroLengths]
      fin_cases b <;> decide
    have hm := Nat.mul_le_mul_right n hlen
    omega
  simp_rw [hD, hZ]
  simp

theorem high_band_pole_separated (n p k : ℕ) (hp : 46*n < p) (hk : k ∈ kernelPoleSet n) :
    ∀ a ∈ (kernelPoleSet n).erase k, ¬ (p : ℤ) ∣ (a : ℤ)-k := by
  intro a ha hd
  have ha' := kernel_pole_address_bounds n a (mem_erase.mp ha).2
  have hk' := kernel_pole_address_bounds n k hk
  have hne := (mem_erase.mp ha).1
  have hval : ((a : ℤ)-k).natAbs < p := by omega
  have hdiv : p ∣ ((a : ℤ)-k).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  exact (not_le_of_gt hval) (Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hdiv)

theorem principal_mem_high_band (n p k ℓ : ℕ) [Fact p.Prime] (hn : 0 < n)
    (hp : 46*n < p) (hk : k ∈ kernelPoleSet n) (f g : ℚ[X])
    (hf : PolyInSubring (sixGateIntegralRing p) f)
    (hg : PolyInSubring (sixGateIntegralRing p) g) :
    localPrincipal n k ℓ f g ∈ sixGateIntegralRing p := by
  let S := sixGateIntegralRing p
  have hnorm : normalization n ∈ S :=
    (sixGateIntegralRing_mem_iff p _).mpr (normalization_high_band_val n p hn hp).ge
  unfold localPrincipal
  apply Padic.localQuotient_integral _ (Padic.regularCofactor_integral n p k hk)
    (Padic.regularCofactor_inv_mem n p k hk (high_band_pole_separated n p k hp hk))
  apply polyInSubring_taylor _ (S.neg_mem (natCast_mem S k))
  exact polyInSubring_mul (polyInSubring_mul (polyInSubring_C hnorm)
    (Padic.numerator_integral n S))
    (polyInSubring_comp (polyInSubring_mul hf hg)
      (polyInSubring_add polyInSubring_X (polyInSubring_C (natCast_mem S _))))

/-- All five coordinates of the regular high-band pole block are integral. -/
theorem high_regularPoleBlock_gauss (n p k : ℕ) [Fact p.Prime] (hn : 0 < n)
    (hp : 46*n < p) (hk : k ∈ kernelPoleSet n) (f g : ℚ[X])
    (hf : PolyInSubring (sixGateIntegralRing p) f)
    (hg : PolyInSubring (sixGateIntegralRing p) g) :
    GaussAtLeast p 0 (highRegularPoleBlock n p k f g) := by
  let S := sixGateIntegralRing p
  have mem_val (z : ℚ) (hz : z ∈ S) : RatValAtLeast p 0 z := by
    exact Or.inr (by exact_mod_cast (sixGateIntegralRing_mem_iff p z).mp hz)
  have hk' := kernel_pole_address_bounds n k hk
  unfold highRegularPoleBlock
  apply gaussAtLeast_sum
  intro ℓ _
  have hc := mem_val _ (S.mul_mem (natCast_mem S ((ℓ+3).choose 4))
    (principal_mem_high_band n p k ℓ hn hp hk f g hf hg))
  have hh : harmonicRegularPart p (ℓ+4) (k-10*n-1) ∈ S :=
    harmonicRegularPart_mem p _ _ (by omega)
  have hz : GaussAtLeast p 0 (zetaSymbol ℓ-MvPolynomial.C
      (harmonicRegularPart p (ℓ+4) (k-10*n-1))) := by
    unfold zetaSymbol
    rw [sub_eq_add_neg, add_comm, ← map_neg]
    have h := gaussAtLeast_affine (p := p) (a := 0) (σ := Fin 4)
      (fun i => if ℓ = 3+2*i.val then 1 else 0) (mem_val _ (S.neg_mem hh))
      (fun i => by
        split_ifs
        · exact mem_val _ S.one_mem
        · exact mem_val _ S.zero_mem)
    simpa only [apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul] using h
  simpa only [add_zero] using gaussAtLeast_mul (gaussAtLeast_C hc) hz

end OddZetaFour.G46.Arithmetic
