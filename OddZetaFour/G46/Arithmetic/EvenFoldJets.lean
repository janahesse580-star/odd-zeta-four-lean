import OddZetaFour.G46.Arithmetic.WeightedRemainder
import OddZetaFour.G46.Arithmetic.EvenSquareTaylor
import OddZetaFour.G46.Arithmetic.FoldedContentBound

/-! The actual E-basis folded jet matrix and its signed row/slot losses. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic
open Padic

private theorem unsignedPoleRadius_sq_int (n k : ℕ) :
    (unsignedPoleRadius n k : ℤ)^2 = (centeredPole n k)^2 := by
  unfold unsignedPoleRadius centeredPole
  by_cases hk : k ≤ center n
  · rw [Nat.sub_eq_zero_of_le hk, zero_max, Nat.cast_sub hk]
  · have hk' : center n ≤ k := by omega
    rw [Nat.sub_eq_zero_of_le hk', _root_.max_zero, Nat.cast_sub hk']
    ring

theorem foldedRadius_square_congruent (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    {s : ℕ} (hs : s ∈ fiberSquaredRadii n p hp r) :
    (p : ℤ) ∣ (s : ℤ)^2-(r.val : ℤ)^2 := by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
  have hr := (mem_filter.mp hk).2
  have hd := foldMod_congruence p hp (centeredPole n k)
  rw [hr] at hd
  let y := foldSign p (centeredPole n k) * centeredPole n k
  change (p : ℤ) ∣ y-(r.val : ℤ) at hd
  have hy : y^2 = (centeredPole n k)^2 := by
    dsimp only [y]
    rw [mul_pow]
    unfold foldSign
    split_ifs <;> ring
  rw [unsignedPoleRadius_sq_int, ← hy, sq_sub_sq]
  exact dvd_mul_of_dvd_right hd _

private theorem polyWeighted_pow_degree (p : ℕ) [Fact p.Prime] (A : ℚ[X]) (v slope : ℤ)
    (hA : PolyWeighted p A v slope) (m : ℕ) :
    PolyWeighted p (A^m) ((m : ℤ)*v) slope := by
  induction m with
  | zero => simpa using polyWeighted_one p slope
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact polyWeighted_mul ih hA

theorem fiberModulus_taylor_weighted (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (r : Fin (p/2+1)) (z : ℤ) (hz : (p : ℤ) ∣ z-(r.val : ℤ)^2) :
    PolyWeighted p (taylor (z : ℚ) (fiberModulusRat n p hp r)) (fiberDegree n p hp r : ℤ) 1 := by
  let S := fiberSquaredRadii n p hp r
  let m (s : ℕ) := poleOrder n (center n-s)
  have hR : fiberModulusRat n p hp r = ∏ s ∈ S, (X-C ((s : ℚ)^2))^m s := by
    change (Polynomial.mapRingHom (Int.castRingHom ℚ))
      (∏ s ∈ S, (X-C ((s : ℤ)^2))^m s) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro s _
    simp [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X]
  have hT : taylor (z : ℚ) (fiberModulusRat n p hp r) =
      ∏ s ∈ S, (X+C ((z-(s : ℤ)^2 : ℤ) : ℚ))^m s := by
    rw [hR]
    change taylorAlgHom (z : ℚ) (∏ s ∈ S, (X-C ((s : ℚ)^2))^m s) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro s _
    rw [map_pow]
    change ((taylor (z : ℚ)) (X-C ((s : ℚ)^2)))^m s = _
    rw [map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast]
  rw [hT, fiberDegree_eq_sum, Nat.cast_sum]
  apply polyWeighted_prod (s := S) (a := fun s => (m s : ℤ)) (slope := 1)
  intro s hs
  have hd : (p : ℤ) ∣ z-(s : ℤ)^2 := by
    rw [show z-(s : ℤ)^2 = (z-(r.val : ℤ)^2)-((s : ℤ)^2-(r.val : ℤ)^2) by ring]
    exact dvd_sub hz (foldedRadius_square_congruent n p hp r hs)
  have hunit : PolyWeighted p (X+C ((z-(s : ℤ)^2 : ℤ) : ℚ)) 1 1 := by
    have hv := polyWeighted_linear_int (p := p) (z-(s : ℤ)^2)
    split_ifs at hv
    exact hv
  simpa only [mul_one] using polyWeighted_pow_degree p _ 1 1 hunit (m s)

def evenFoldJetMatrixAt (n p : ℕ) (hp : 0 < p) (shifts : Fin (p/2+1) → ℤ) :
    Matrix (Fin (fourRank n)) (FoldedSlot n p hp) ℚ :=
  fun i a => (taylor (shifts a.1 : ℚ) ((B40a.inSquareBasis i) %ₘ fiberModulusRat n p hp a.1)).coeff a.2.val

theorem evenFoldJetMatrixAt_eq_mul (n p : ℕ) (hp : 0 < p) (shifts : Fin (p/2+1) → ℤ) :
    (evenFoldJetMatrixAt n p hp shifts).map MvPolynomial.C =
      Padic.changeMatrix n * (foldJetMatrixAt n p hp shifts).map MvPolynomial.C := by
  classical
  apply Matrix.ext
  intro i a
  let L : ℚ[X] →ₗ[ℚ] ℚ :=
    (Polynomial.lcoeff ℚ a.2.val).comp ((taylor (shifts a.1 : ℚ)).comp
      (modByMonicHom (fiberModulusRat n p hp a.1)))
  have hi : (B40a.inSquareBasis i).natDegree < fourRank n := by
    rw [B40a.inSquareBasis_degree]
    exact i.isLt
  have h := (B40a.inSquareBasis i).as_sum_range_C_mul_X_pow' hi
  rw [← Fin.sum_univ_eq_sum_range] at h
  have hL := congrArg L h
  simp only [map_sum, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul] at hL
  change MvPolynomial.C (L (B40a.inSquareBasis i)) =
    ∑ j : Fin (fourRank n), MvPolynomial.C ((B40a.inSquareBasis i).coeff j) *
      MvPolynomial.C (L (X^j.val))
  rw [hL, map_sum]
  simp only [map_mul]

theorem Hpoly_eq_evenFoldJet_mul_blockDiagonalAt (n p : ℕ) (hp : 0 < p)
    (shifts : Fin (p/2+1) → ℤ) :
    Hpoly n = (evenFoldJetMatrixAt n p hp shifts).map MvPolynomial.C *
      Matrix.blockDiagonal' (foldedMomentBlockAt n p hp shifts) *
      ((evenFoldJetMatrixAt n p hp shifts).map MvPolynomial.C).transpose := by
  rw [Padic.Hpoly_congruence, Hpow_eq_foldJet_mul_blockDiagonalAt n p hp shifts,
    evenFoldJetMatrixAt_eq_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

abbrev evenFoldJetMatrix (n p : ℕ) (hp : 0 < p) :=
  evenFoldJetMatrixAt n p hp fun r => (r.val : ℤ)^2

def evenFoldSlotDegree (n p : ℕ) (hp : 0 < p) (a : FoldedSlot n p hp) : ℕ :=
  if a.1.val = 0 then 140*n/p else a.2.val

private theorem nat_not_dvd_two_mul_radius (p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (r : Fin (p/2+1)) (hr : r.val ≠ 0) :
    ¬(p : ℤ) ∣ 2*(r.val : ℤ) := by
  have hpr : p.Prime := Fact.out
  have hlt : r.val < p := by have := r.isLt; omega
  intro h
  have hd : p ∣ 2*r.val := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  rcases hpr.dvd_mul.mp hd with h2 | h0
  · exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h2)
  · exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) h0)

theorem evenFoldJetMatrix_weighted (n p : ℕ) [Fact p.Prime] (hp : 0 < p) (hp2 : 2 < p)
    (hn : 140*n ≤ p^2) (i : Fin (fourRank n)) (a : FoldedSlot n p hp) :
    RatValAtLeast p (-min (evenFoldSlotDegree n p hp a : ℚ) ((2*i.val/p : ℕ) : ℚ))
      (evenFoldJetMatrix n p hp i a) := by
  have hi : 2*i.val < p^2 := by have := i.isLt; unfold fourRank at this; omega
  let B := fiberModulusRat n p hp a.1
  let A := B40a.inSquareBasis i
  let x : ℤ := a.1.val
  have hw : PolyWeighted p (taylor ((x^2 : ℤ) : ℚ) B) (B.natDegree : ℤ) 1 :=
    fiberModulus_taylor_weighted n p hp a.1 (x^2) (by simp [x])
  have hB : B.Monic := fiberModulusRat_monic n p hp a.1
  have h := i.isLt
  change RatValAtLeast p _ ((taylor ((x^2 : ℤ) : ℚ) (A %ₘ B)).coeff a.2.val)
  unfold evenFoldSlotDegree
  split_ifs with hz
  · have hx : x = 0 := by simp [x, hz]
    rw [hx, zero_pow (by decide : (2 : ℕ) ≠ 0), Int.cast_zero, taylor_zero]
    have hrow : 2*i.val/p ≤ 140*n/p := by apply Nat.div_le_div_right; unfold fourRank at h; omega
    rw [min_eq_right (by exact_mod_cast hrow), ← Int.cast_natCast, ← Int.cast_neg]
    apply ratValAtLeast_intCast_iff.mpr
    have hA := fun j => valAtLeast_squareBasis_center p i.val hi j
    have hB₀ : PolyWeighted p B (0*(B.natDegree : ℤ)) 0 := by
      rw [hx, zero_pow (by decide : (2 : ℕ) ≠ 0), Int.cast_zero, taylor_zero] at hw
      intro j
      by_cases hj : B.natDegree < j
      · rw [coeff_eq_zero_of_natDegree_lt hj]
        exact valAtLeast_zero _ _
      · apply valAtLeast_mono (hw j)
        simp only [zero_mul, sub_zero, one_mul]
        exact sub_nonneg.mpr (by exact_mod_cast Nat.le_of_not_gt hj)
    have hA₀ : PolyWeighted p A (-((2*i.val/p : ℕ) : ℤ)) 0 := by
      intro j
      simpa only [zero_mul, sub_zero, A] using hA j
    simpa only [zero_mul, sub_zero] using
      polyWeighted_modByMonic p A B hB _ 0 hA₀ hB₀ a.2.val
  · simpa only [Int.cast_neg, Int.cast_min, Int.cast_natCast] using
      (ratValAtLeast_intCast_iff.mpr (valAtLeast_taylor_remainder_min p (2*i.val/p)
        ((x^2 : ℤ) : ℚ) A B hB
        (valAtLeast_squareBasis_taylor_unit p i.val hi x (nat_not_dvd_two_mul_radius p hp2 a.1 hz))
        hw a.2.val))

end OddZetaFour.G46.Arithmetic

