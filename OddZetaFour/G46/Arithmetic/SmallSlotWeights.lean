import OddZetaFour.G46.Arithmetic.SmallPeriodicActual
import OddZetaFour.G46.Arithmetic.OrdinaryFoldedCost
import OddZetaFour.G46.Arithmetic.RadiusWallSet

/-! Small-band estimates used at the finitely many exceptional lattice
classes, and the arithmetic of the positive tail of the slot weights. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

def smallActualScore (n p : ℕ) (r : ℤ) : ℕ :=
  (diagonalClassCost n p (poleAliasMultiplicity n p r) (centeredZeroAliases n p r)).toNat

private theorem hits_floor_bounds (a b x : ℤ) (p : ℕ) (hp : 0 < p) :
    (b-a)/(p : ℤ) ≤ Certificate.hits a b x p ∧
    Certificate.hits a b x p ≤ (b-a)/(p : ℤ)+1 := by
  have h := periodicDiscrepancy_bounds a b ((1 : ℕ) / (p : ℝ)) ((x : ℝ)/p)
  rw [periodicDiscrepancy_at_nat_ratio a b x 1 p hp] at h
  simp only [Nat.cast_one, mul_one] at h
  omega

private theorem small_bound_pole_blocks (n p : ℕ) (hp : 0 < p) (r : ℤ) :
    poleAliasMultiplicity n p r ≤
      (∑ b : Fin 10, (((46-2*offsets b)*n / p : ℕ) : ℤ)) + 20 := by
  rw [poleAliasMultiplicity_eq_hits n p hp]
  calc
    _ ≤ ∑ b : Fin 10, ((((46-2*offsets b)*n / p : ℕ) : ℤ) + 2) := by
      apply sum_le_sum
      intro b _
      let R : ℤ := Padic.poleRadius n b
      have hR : 0 ≤ R := by dsimp only [R]; exact Int.natCast_nonneg _
      have hb := offset_le b
      have hlen : R- -R = (((46-2*offsets b)*n : ℕ) : ℤ) := by
        unfold R Padic.poleRadius
        push_cast [Nat.cast_sub (show offsets b ≤ 23 by omega), Nat.cast_sub hb]
        ring
      rw [hits_closed_eq_hits_add_endpoint _ _ _ p hp (show -R ≤ R by omega)]
      have hh := (hits_floor_bounds (-R) R r p hp).2
      rw [hlen, ← Int.natCast_div] at hh
      split_ifs <;> omega
    _ = _ := by rw [sum_add_distrib]; norm_num

private theorem small_bound_zero_blocks (n p : ℕ) (hp : 0 < p) (r : ℤ) :
    2*(∑ b : Fin 5, ((zeroLength b*n / p : ℕ) : ℤ)) ≤ centeredZeroAliases n p r := by
  rw [centeredZeroAliases_eq_hits n p hp, mul_sum]
  apply sum_le_sum
  intro b _
  let a := zeroRadiusLow b*n
  let c := zeroRadiusHigh b*n
  have hl : c-a = ((zeroLength b*n : ℕ) : ℤ) := by
    unfold c a
    rw [Nat.cast_mul, zeroLength_eq_radii]
    ring
  have h1 := (hits_floor_bounds a c r p hp).1
  have h2 := (hits_floor_bounds (-c-1) (-a-1) r p hp).1
  rw [hl, ← Int.natCast_div] at h1
  rw [show -a-1 - (-c-1) = c-a by ring, hl, ← Int.natCast_div] at h2
  dsimp only [a,c] at h1 h2
  simp only [← neg_mul] at h2
  omega

theorem smallActualScore_le (n p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hsq : 46*n < p^2) (r : ℤ) :
    smallActualScore n p r ≤ 24 := by
  have h1 := small_bound_pole_blocks n p (by omega) r
  have h2 := small_bound_zero_blocks n p (by omega) r
  unfold smallActualScore diagonalClassCost
  rw [normalization_first_layer n p hp hsq]
  apply Int.toNat_le.mpr
  exact max_le (by decide) (by omega)

/-- Off the finite radius walls, the actual slot cost equals the frozen
periodic score. -/
theorem smallActualScore_eq_periodic (n p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hsq : 46*n < p^2) (r : Fin (p/2+1))
    (hr : r ∉ radiusWallSet n p (by omega)) :
    smallActualScore n p r.val =
      (smallPeriodicScore ((n : ℝ)/p) ((r.val : ℝ)/p)).toNat := by
  have hp0 : 0 < p := by omega
  -- The exact cost at the folded representative follows from the off-wall
  -- closed-to-half-open corrections, independently of the chosen pole.
  have hP (b : Fin 10) :
      periodicDiscrepancy (-smallPoleRadius b) (smallPoleRadius b)
        ((n : ℝ)/p) ((r.val : ℝ)/p) =
        Certificate.hits (-(Padic.poleRadius n b : ℤ)) (Padic.poleRadius n b) r.val p -
          (((46-2*offsets b)*n / p : ℕ) : ℤ) := by
    have hb := offset_le b
    have hlen : (((46-2*offsets b)*n : ℕ) : ℤ) =
        (smallPoleRadius b-(-smallPoleRadius b))*n := by
      unfold smallPoleRadius
      push_cast [Nat.cast_sub hb]
      ring
    have hrad : (Padic.poleRadius n b : ℤ) = smallPoleRadius b*n := by
      unfold Padic.poleRadius smallPoleRadius
      push_cast [Nat.cast_sub (show offsets b ≤ 23 by omega)]
      rfl
    have hw := periodicDiscrepancy_at_nat_ratio (-smallPoleRadius b) (smallPoleRadius b)
      (r.val : ℤ) n p hp0
    simp only [Int.cast_natCast] at hw
    rw [hw, Int.natCast_div, hlen, hrad, neg_mul]
  have hZ (b : Fin 5) :
      periodicDiscrepancy (-zeroRadiusHigh b) (-zeroRadiusLow b)
        ((n : ℝ)/p) ((r.val : ℝ)/p) +
      periodicDiscrepancy (zeroRadiusLow b) (zeroRadiusHigh b)
        ((n : ℝ)/p) ((r.val : ℝ)/p) =
      (Certificate.hits (zeroRadiusLow b*n) (zeroRadiusHigh b*n) r.val p +
        Certificate.hits (-zeroRadiusHigh b*n) (-zeroRadiusLow b*n) r.val p) -
        2*(((zeroLength b*n / p : ℕ) : ℤ)) := by
    have h : -zeroRadiusLow b-(-zeroRadiusHigh b) = zeroRadiusHigh b-zeroRadiusLow b := by ring
    have hu := periodicDiscrepancy_at_nat_ratio (-zeroRadiusHigh b) (-zeroRadiusLow b)
      (r.val : ℤ) n p hp0
    have hv := periodicDiscrepancy_at_nat_ratio (zeroRadiusLow b) (zeroRadiusHigh b)
      (r.val : ℤ) n p hp0
    simp only [Int.cast_natCast] at hu hv
    rw [hu,hv, Int.natCast_div, Nat.cast_mul,
      zeroLength_eq_radii, h, neg_mul, neg_mul]
    ring
  have hM : poleAliasMultiplicity n p r.val = ∑ b : Fin 10,
      Certificate.hits (-(Padic.poleRadius n b : ℤ)) (Padic.poleRadius n b) r.val p := by
    apply poleAliasMultiplicity_eq_halfOpen_off_walls n p hp0
    intro b
    have h : (-((23-offsets b : ℕ) : ℤ)) ∈ signedRoomWalls := by
      fin_cases b <;> decide +kernel
    unfold Padic.poleRadius
    rw [Nat.cast_mul, ← neg_mul]
    exact not_modEq_of_not_radiusWall hr h
  have hz : centeredZeroAliases n p r.val = ∑ b : Fin 5,
      (Certificate.hits (zeroRadiusLow b*n) (zeroRadiusHigh b*n) r.val p +
       Certificate.hits (-zeroRadiusHigh b*n) (-zeroRadiusLow b*n) r.val p) := by
    rw [centeredZeroAliases_eq_hits n p hp0]
    apply sum_congr rfl
    intro b _
    rw [hits_shift_back_eq_off_endpoints _ _ _ _ (by exact_mod_cast hp0)]
    · intro hd
      have h : -zeroRadiusHigh b ∈ signedRoomWalls := by fin_cases b <;> decide +kernel
      apply not_modEq_of_not_radiusWall hr h
      apply Int.modEq_iff_dvd.mpr
      simpa only [neg_sub] using Int.dvd_neg.mpr hd
    · intro hd
      have h : -zeroRadiusLow b ∈ signedRoomWalls := by fin_cases b <;> decide +kernel
      apply not_modEq_of_not_radiusWall hr h
      apply Int.modEq_iff_dvd.mpr
      simpa only [neg_sub] using Int.dvd_neg.mpr hd
  unfold smallActualScore diagonalClassCost smallPeriodicScore smallPeriodicRaw
  rw [hM, hz, normalization_first_layer n p hp hsq]
  simp_rw [hP, hZ, sum_sub_distrib, ← mul_sum]
  congr 2
  ring

def smallSlotEnvelope (q B : ℕ) : ℕ := (q+1)*B+(B-1)^2/4

private theorem small_envelope_tail :
    ∀ B : Fin 25, (∑ j ∈ range 12, (B.val-2*(j+1))) = (B.val-1)^2/4 := by
  decide +kernel

theorem smallSlotEnvelope_prefix_le (q B l : ℕ) (hB : B ≤ 24) :
    (∑ j ∈ range l, (B-2*(j-q))) ≤ smallSlotEnvelope q B := by
  have hfull : (∑ j ∈ range (q+1+12), (B-2*(j-q))) = smallSlotEnvelope q B := by
    rw [sum_range_add]
    have hfirst : (∑ j ∈ range (q+1), (B-2*(j-q))) = (q+1)*B := by
      calc
        _ = ∑ _j ∈ range (q+1), B := by
          apply sum_congr rfl
          intro j hj
          have hj' := mem_range.mp hj
          simp [show j-q=0 by omega]
        _ = _ := by simp
    rw [hfirst]
    simp only [show ∀ j : ℕ, q+1+j-q = j+1 from fun j => by omega]
    exact congrArg ((q+1)*B+·) (small_envelope_tail ⟨B, by omega⟩)
  have hmax :
      (∑ j ∈ range (max l (q+1+12)), (B-2*(j-q))) = smallSlotEnvelope q B := by
    rw [← sum_subset (range_mono (le_max_right l (q+1+12)))]
    · exact hfull
    · intro j _ hnj
      have hd : q+1+12 ≤ j := Nat.not_lt.mp (fun h => hnj (mem_range.mpr h))
      exact Nat.sub_eq_zero_of_le (by omega)
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left l (q+1+12)))
    (fun _ _ _ => Nat.zero_le _)).trans_eq hmax

end OddZetaFour.G46.Arithmetic
