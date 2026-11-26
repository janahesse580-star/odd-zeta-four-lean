import OddZetaFour.G46.Arithmetic.SmallPeriodicProfile
import OddZetaFour.G46.Arithmetic.PoleAliasCounts
import OddZetaFour.G46.Arithmetic.Normalization

/-! Exact identification of the first-layer diagonal costs with the
normalized small-period profile outside finitely many residue walls. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

theorem periodicDiscrepancy_at_nat_ratio (a b x : ℤ) (n p : ℕ) (hp : 0 < p) :
    periodicDiscrepancy a b ((n : ℝ)/p) ((x : ℝ)/p) =
      Certificate.hits (a*n) (b*n) x p - ((b-a)*n)/(p : ℤ) := by
  have hterm (c : ℤ) :
      (c : ℝ)*((n : ℝ)/(p : ℝ))-(x : ℝ)/(p : ℝ) =
        (((c*n-x : ℤ) : ℝ)/(p : ℝ)) := by
    rw [← mul_div_assoc, ← sub_div]
    push_cast
    ring
  have hterm' :
      ((b-a : ℤ) : ℝ)*((n : ℝ)/(p : ℝ)) =
        ((((b-a)*n : ℤ) : ℝ)/(p : ℝ)) := by
    rw [← mul_div_assoc, Int.cast_mul, Int.cast_natCast]
  unfold periodicDiscrepancy Certificate.hits
  rw [hterm b, hterm a, hterm']
  simp only [Int.floor_div_natCast, Int.floor_intCast]

private theorem poleRadiusInt_eq (n : ℕ) (b : Fin 10) :
    (Padic.poleRadius n b : ℤ) = smallPoleRadius b*n := by
  have hb := offset_le b
  unfold Padic.poleRadius smallPoleRadius
  push_cast [Nat.cast_sub (by omega : offsets b ≤ 23)]
  rfl

private theorem poleLenInt_eq (n : ℕ) (b : Fin 10) :
    (((46-2*offsets b)*n : ℕ) : ℤ) = (smallPoleRadius b-(-smallPoleRadius b))*n := by
  have hb := offset_le b
  unfold smallPoleRadius
  push_cast [Nat.cast_sub hb]
  ring

/-- Excluding closed-interval endpoint residues is sufficient to recover the
exact main cost of the real first prime layer. -/
theorem actual_small_periodic_cost_eq (n p k : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hsq : 46*n < p^2) (hk : k ∈ kernelPoleSet n)
    (hWallPole : ∀ b : Fin 10,
      ¬ (-(Padic.poleRadius n b : ℤ) ≡ (center n : ℤ)-k [ZMOD (p : ℤ)]))
    (hWallZero : ∀ b : Fin 5, ¬ (p : ℤ) ∣ -zeroRadiusHigh b*n - ((center n : ℤ)-k))
    (hWallZero' : ∀ b : Fin 5, ¬ (p : ℤ) ∣ -zeroRadiusLow b*n - ((center n : ℤ)-k)) :
    4 + cofactorAliasMultiplicity n p k + (poleOrder n k : ℤ) -
        (numeratorAliasCount n p (-(k : ℤ)) : ℤ) -
          padicValRat p (normalization n) =
      smallPeriodicRaw ((n : ℝ)/p) ((((center n : ℤ)-k : ℤ) : ℝ)/p) := by
  let x : ℤ := (center n : ℤ)-k
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hM := poleAliasMultiplicity_eq_halfOpen_off_walls n p hp0 x hWallPole
  have hZ := numeratorAliasCount_eq_hits n p hp0 (-(k : ℤ))
  have hx : -(k : ℤ) + (center n : ℤ) = x := by
    dsimp [x]
    ring
  rw [hx] at hZ
  have hZ' : (numeratorAliasCount n p (-(k : ℤ)) : ℤ) =
      ∑ b : Fin 5, (Certificate.hits (zeroRadiusLow b*n) (zeroRadiusHigh b*n) x p +
        Certificate.hits (-zeroRadiusHigh b*n) (-zeroRadiusLow b*n) x p) := by
    rw [hZ]
    apply sum_congr rfl
    intro b _
    rw [hits_shift_back_eq_off_endpoints _ _ _ _ (by exact_mod_cast hp0) (hWallZero b) (hWallZero' b)]
  have hP (b : Fin 10) :
      periodicDiscrepancy (-smallPoleRadius b) (smallPoleRadius b) ((n : ℝ)/p) ((x : ℝ)/p) =
        Certificate.hits (-(Padic.poleRadius n b : ℤ)) (Padic.poleRadius n b) x p -
          (((46-2*offsets b)*n / p : ℕ) : ℤ) := by
    rw [periodicDiscrepancy_at_nat_ratio _ _ _ _ _ hp0, Int.natCast_div, poleLenInt_eq,
      poleRadiusInt_eq, neg_mul]
  have hZscore (b : Fin 5) :
      periodicDiscrepancy (-zeroRadiusHigh b) (-zeroRadiusLow b) ((n : ℝ)/p) ((x : ℝ)/p) +
        periodicDiscrepancy (zeroRadiusLow b) (zeroRadiusHigh b) ((n : ℝ)/p) ((x : ℝ)/p) =
      (Certificate.hits (zeroRadiusLow b*n) (zeroRadiusHigh b*n) x p +
        Certificate.hits (-zeroRadiusHigh b*n) (-zeroRadiusLow b*n) x p) -
          2*(((zeroLength b*n / p : ℕ) : ℤ)) := by
    have hv : -zeroRadiusLow b - (-zeroRadiusHigh b) = zeroRadiusHigh b-zeroRadiusLow b := by
      ring
    rw [periodicDiscrepancy_at_nat_ratio _ _ _ _ _ hp0,
      periodicDiscrepancy_at_nat_ratio _ _ _ _ _ hp0, Int.natCast_div, Nat.cast_mul,
      zeroLength_eq_radii, hv]
    ring
  change 4 + cofactorAliasMultiplicity n p k + (poleOrder n k : ℤ) -
      (numeratorAliasCount n p (-(k : ℤ)) : ℤ) - padicValRat p (normalization n) =
    smallPeriodicRaw ((n : ℝ)/p) ((x : ℝ)/p)
  have hcof := cofactorAliasMultiplicity_add_order_eq_poleAlias n p k hk
  change cofactorAliasMultiplicity n p k + (poleOrder n k : ℤ) = poleAliasMultiplicity n p x at hcof
  have hbase : 4 + cofactorAliasMultiplicity n p k + (poleOrder n k : ℤ) =
      4 + poleAliasMultiplicity n p x := by linarith only [hcof]
  rw [hbase, hM, hZ', normalization_first_layer n p hp hsq]
  unfold smallPeriodicRaw
  simp_rw [hP, hZscore, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end OddZetaFour.G46.Arithmetic
