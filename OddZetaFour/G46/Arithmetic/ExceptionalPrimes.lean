import OddZetaFour.G46.Arithmetic.CofactorWeights
import OddZetaFour.G46.Arithmetic.Normalization
import OddZetaFour.G46.Arithmetic.Content
import OddZetaFour.G46.Arithmetic.SignedCauchyBinet

/-! A uniform coarse estimate for primes at exceptional frequency points
bounded away from zero. This estimate uses the actual content and matrix. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem normalization_floor (n p : ℕ) [Fact p.Prime] (hp : 2 < p) (hband : n < 2*p)
    (hsq : 140*n < p^2) : -320 ≤ padicValRat p (normalization n) := by
  rw [normalization_first_layer n p hp (by omega)]
  have hzero (b : Fin 5) : ((zeroLength b*n/p : ℕ) : ℤ) ≤ 32 := by
    have hh : zeroLength b*n ≤ 16*n := by
      apply Nat.mul_le_mul_right
      rw [Padic.zone_zeroLengths]
      fin_cases b <;> decide
    have : zeroLength b*n/p < 33 :=
      (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr (by omega)
    omega
  have hsum : (∑ b : Fin 5, ((zeroLength b*n/p : ℕ) : ℤ)) ≤ 160 := by
    calc
      _ ≤ ∑ _ : Fin 5, (32 : ℤ) := Finset.sum_le_sum fun b _ => hzero b
      _ = 160 := by norm_num
  have hpos : 0 ≤ ∑ b : Fin 10, (((46-2*offsets b)*n/p : ℕ) : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  omega

private theorem principal_coarse (n p k ℓ : ℕ) [Fact p.Prime] (hk : k ∈ kernelPoleSet n)
    (hp : 2 < p) (hband : n < 2*p) (hsq : 140*n < p^2) (f g : ℚ[X])
    (hf : PolyInSubring (sixGateIntegralRing p) f)
    (hg : PolyInSubring (sixGateIntegralRing p) g) :
    ValAtLeast p (-1620) (localPrincipal n k ℓ f g) := by
  let β := padicValRat p (normalization n)
  let A := taylor (-(k : ℚ)) (C (normalization n)*numerator n)
  let D := taylor (-(k : ℚ)) (regularDenominator n k)
  let U := taylor (-(k : ℚ)) ((f*g).comp (X+C (center n : ℚ)))
  let j := poleOrder n k-ℓ
  let S := sixGateIntegralRing p
  have hA : PolyWeighted p A β 1 := by
    have hh : PolyWeighted p A β 0 := by
      simpa only [A, β, Int.cast_neg, Int.cast_natCast] using
        (shifted_kernel_numerator_weighted n p (-(k : ℤ))).1
    intro k
    apply valAtLeast_mono (hh k)
    simp
  have hu : PolyInSubring S U :=
    polyInSubring_taylor (polyInSubring_comp (polyInSubring_mul hf hg)
      (polyInSubring_add polyInSubring_X (polyInSubring_C (natCast_mem S _))))
      (S.neg_mem (natCast_mem S _))
  have hU : PolyWeighted p U 0 1 := by
    intro k
    exact valAtLeast_mono (Padic.atLeast_of_integral p (hu k)) (by simp)
  have hAU : PolyWeighted p (A*U) β 1 := by simpa using polyWeighted_mul hA hU
  obtain ⟨hDval, hD⟩ := cofactor_first_layer n p k hk (by omega)
  have hDu : ValAtLeast p (-cofactorAliasMultiplicity n p k) (D.coeff 0)⁻¹ := by
    right
    rw [padicValRat.inv]
    exact neg_le_neg hDval.le
  have hv := localQuotient_weighted p (A*U) D β _ 1 hAU hD hDu j
  have hb : -320 ≤ β := normalization_floor n p hp hband hsq
  have ha := cofactorAliasMultiplicity_le n p k hband
  have hj : j ≤ 10 := by
    dsimp [j]
    rw [← kernelPoleOrder_eq_poleOrder]
    exact (Nat.sub_le _ _).trans (kernel_pole_order_le n k)
  unfold localPrincipal
  rw [taylor_mul]
  apply valAtLeast_mono hv
  omega

private theorem harmonic_coarse (p d m : ℕ) [Fact p.Prime] (hd : d ≤ 14)
    (hm : m < p^2) : ValAtLeast p (-14) (lowerHarmonic d m) := by
  unfold lowerHarmonic
  apply valAtLeast_sum
  intro j hj
  have hj' := mem_Icc.mp hj
  have hjpos : 0 < j := by omega
  have hv : padicValNat p j < 2 := by
    by_contra! h
    have hdiv := (padicValNat_dvd_iff_le (ne_of_gt hjpos)).mpr h
    exact (not_le_of_gt (lt_of_le_of_lt hj'.2 hm)) (Nat.le_of_dvd hjpos hdiv)
  right
  rw [one_div, padicValRat.inv, padicValRat.pow, padicValRat.of_nat]
  have hmul : (d : ℤ)*(padicValNat p j : ℤ) ≤ 14*1 := by
    apply mul_le_mul
    · exact_mod_cast hd
    · exact_mod_cast (show padicValNat p j ≤ 1 by omega)
    · exact Int.natCast_nonneg _
    · norm_num
  omega

private theorem entry_coarse (n p : ℕ) [Fact p.Prime] (hp : 2 < p) (hband : n < 2*p)
    (hsq : 140*n < p^2) (f g : ℚ[X])
    (hf : PolyInSubring (sixGateIntegralRing p) f)
    (hg : PolyInSubring (sixGateIntegralRing p) g) :
    GaussAtLeast p (-1700) (fourEntry n f g) := by
  unfold fourEntry
  apply gaussAtLeast_sum
  intro k hk
  rw [← kernelPoleSet_eq_poleList] at hk
  have hk' := kernel_pole_address_bounds n k hk
  apply gaussAtLeast_sum
  intro ℓ hℓ
  have hℓ' : ℓ ≤ 10 := by
    apply (mem_Icc.mp hℓ).2.trans
    rw [← kernelPoleOrder_eq_poleOrder]
    exact kernel_pole_order_le n k
  have hc : RatValAtLeast p (-1620) ((ℓ+3).choose 4 * localPrincipal n k ℓ f g) := by
    apply (ratValAtLeast_intCast_iff (a := -1620)).mpr
    simpa only [zero_add] using valAtLeast_mul (valAtLeast_natCast p ((ℓ+3).choose 4))
      (principal_coarse n p k ℓ hk hp hband hsq f g hf hg)
  have hh : RatValAtLeast p (-14) (-lowerHarmonic (ℓ+4) (k-10*n-1)) := by
    apply (ratValAtLeast_intCast_iff (a := -14)).mpr
    exact valAtLeast_neg (harmonic_coarse p _ _ (by omega) (by omega))
  have hz : GaussAtLeast p (-14) (zetaSymbol ℓ -
      MvPolynomial.C (lowerHarmonic (ℓ+4) (k-10*n-1))) := by
    unfold zetaSymbol
    rw [sub_eq_add_neg, add_comm, ← map_neg]
    have h := gaussAtLeast_affine (p := p) (a := -14) (σ := Fin 4)
      (fun i => if ℓ = 3+2*i.val then 1 else 0) hh
      (fun i => by
        split_ifs
        · right
          simp
        · exact ratValAtLeast_zero _ _)
    simpa only [apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul] using h
  exact gaussAtLeast_mono (gaussAtLeast_mul (gaussAtLeast_C hc) hz) (by norm_num)

private theorem basis_scaling_floor (n p : ℕ) [Fact p.Prime] (hband : n < 2*p)
    (hsq : 140*n < p^2) :
    -(600 : ℤ)*(fourRank n : ℤ) ≤ padicValRat p (basisFactor n) := by
  have h (i : Fin (fourRank n)) : ValAtLeast p (-300) (B40a.squareScaling i.val) := by
    have hi := i.isLt
    unfold fourRank at hi
    unfold B40a.squareScaling
    split_ifs
    · exact valAtLeast_mono (valAtLeast_one p) (by norm_num)
    · rw [div_eq_mul_inv]
      have hfac : ValAtLeast p (-300) (((2*i.val).factorial : ℚ)⁻¹) := by
        right
        rw [padicValRat.inv, padicValRat_factorial_lt_sq p _ (by omega)]
        have hu : 2*i.val/p < 301 :=
          (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr (by omega)
        omega
      simpa only [zero_add, Nat.cast_ofNat] using valAtLeast_mul (valAtLeast_natCast p 2) hfac
  have hv := valAtLeast_prod Finset.univ (fun i : Fin (fourRank n) => B40a.squareScaling i.val)
    (fun _ => -300) (fun i _ => h i)
  have hv' := hv.resolve_left (prod_ne_zero_iff.mpr fun i _ => B40a.squareScaling_ne_zero i.val)
  unfold basisFactor
  rw [padicValRat.pow]
  simp only [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv'
  push_cast
  omega

/-- A fixed-constant valuation cost for an exceptional prime. Since each
nonzero rational frequency endpoint specifies at most one prime at each n,
finitely many such points contribute at most order n log n. -/
theorem content_coarse_at_frequency (n p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hband : n < 2*p) (hsq : 140*n < p^2) :
    -(2300 : ℤ)*(fourRank n : ℤ) ≤ padicValRat p (content n) := by
  have hh := gaussAtLeast_det_separable (Hpow n) (fun _ => -1700) (fun _ => 0)
    (fun i j => by
      simpa only [add_zero, Hpow] using entry_coarse n p hp hband hsq _ _
        (polyInSubring_pow (polyInSubring_X (S := sixGateIntegralRing p)) (2*i.val))
        (polyInSubring_pow (polyInSubring_X (S := sixGateIntegralRing p)) (2*j.val)))
  have hh' : GaussAtLeast p ((-(1700 : ℤ)*(fourRank n : ℤ)) : ℚ) (Hpow n).det := by
    simpa [nsmul_eq_mul, mul_comm] using hh
  apply content_padicValRat_ge_of_coeff n p (-(2300 : ℤ)*(fourRank n : ℤ)) (by
    have hn : 0 ≤ (fourRank n : ℤ) := Int.natCast_nonneg _
    omega)
  intro m
  have h := Hpoly_coeff_bound_of_Hpow n p (-(1700 : ℤ)*(fourRank n : ℤ))
    (fun m => ratValAtLeast_intCast_iff.mp (by
      push_cast
      exact hh' m)) m
  apply valAtLeast_mono h
  have hb := basis_scaling_floor n p hband hsq
  omega

theorem exceptional_primeExponent_le (n p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hband : n < 2*p) (hsq : 140*n < p^2) :
    primeExponent n p ≤ 2300 * (fourRank n : ℝ) := by
  unfold primeExponent
  have hnonneg : 0 ≤ (2300 : ℤ)*(fourRank n : ℤ) := by positivity
  have h := content_coarse_at_frequency n p hp hband hsq
  exact_mod_cast (max_le hnonneg (by linarith) :
      max (0 : ℤ) (-padicValRat p (content n)) ≤ 2300*(fourRank n : ℤ))

/-- Wall frequencies are a fixed finite set, so they can contribute only
linearly many valuation units times the logarithm of the prime bound. -/
theorem exceptional_primeSum_le (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (walls : Finset ℚ)
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ n < 2*p ∧ 140*n < p^2 ∧ p ≤ 140*n)
    (hwalls : ∀ p ∈ S, (p : ℚ)/(n : ℚ) ∈ walls) :
    (∑ p ∈ S, primeExponent n p*Real.log (p : ℝ)) ≤
      (walls.card : ℝ)*(2300*(fourRank n : ℝ)*Real.log (140*(n : ℝ))) := by
  have hcard : S.card ≤ walls.card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ => (p : ℚ)/(n : ℚ)) hwalls ?_
    intro a ha b hb hab
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    dsimp only at hab
    field_simp [hnq] at hab
    exact_mod_cast hab
  have hlog : 0 ≤ Real.log (140*(n : ℝ)) := by
    apply Real.log_nonneg
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc
    _ ≤ ∑ p ∈ S, 2300*(fourRank n : ℝ)*Real.log (140*(n : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime,hp₀,hband,hsq,hmax⟩ := hS p hp
      letI : Fact p.Prime := ⟨hprime⟩
      have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      apply mul_le_mul (exceptional_primeExponent_le n p hp₀ hband hsq)
      · apply Real.log_le_log hpos
        exact_mod_cast hmax
      · exact Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
      · positivity
    _ = (S.card : ℝ)*(2300*(fourRank n : ℝ)*Real.log (140*(n : ℝ))) := by
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by positivity) hlog)

end OddZetaFour.G46.Arithmetic
