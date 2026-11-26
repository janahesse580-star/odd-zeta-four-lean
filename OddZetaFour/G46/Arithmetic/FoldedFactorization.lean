import OddZetaFour.G46.Arithmetic.SignedCauchyBinet
import OddZetaFour.G46.Padic.Stage2B.UnmatchedTransport
import Mathlib.Data.Matrix.Block

/-! Exact folded polynomial moment factorization for arbitrary prime bases. -/

noncomputable section

open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic

open Padic

/-- The original pole addresses in the residue class of one folded radius. -/
def poleFiber (n p : ℕ) (hp : 0 < p) (r : Fin (p / 2 + 1)) : Finset ℕ :=
  (kernelPoleSet n).filter (fun k => foldMod p hp (centeredPole n k) = r)

theorem sum_poleFiber {R : Type*} [AddCommMonoid R] (n p : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∑ k ∈ kernelPoleSet n, f k) = ∑ r : Fin (p / 2 + 1), ∑ k ∈ poleFiber n p hp r, f k := by
  exact (Finset.sum_fiberwise_of_maps_to (g := fun k => foldMod p hp (centeredPole n k))
    (fun _ _ => Finset.mem_univ _) f).symm

/-- Use one factor per squared node, even when both reflected addresses occur. -/
def fiberSquaredRadii (n p : ℕ) (hp : 0 < p) (r : Fin (p / 2 + 1)) : Finset ℕ :=
  (poleFiber n p hp r).image (unsignedPoleRadius n)

def fiberModulus (n p : ℕ) (hp : 0 < p) (r : Fin (p / 2 + 1)) : ℤ[X] :=
  ∏ s ∈ fiberSquaredRadii n p hp r,
    (X - C ((s : ℤ)^2)) ^ poleOrder n (center n - s)

theorem fiberModulus_monic (n p : ℕ) (hp : 0 < p) (r : Fin (p / 2 + 1)) :
    (fiberModulus n p hp r).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro s _
  exact (monic_X_sub_C _).pow _

def fiberModulusRat (n p : ℕ) (hp : 0 < p) (r : Fin (p / 2 + 1)) : ℚ[X] :=
  (fiberModulus n p hp r).map (Int.castRingHom ℚ)

theorem fiberModulusRat_monic (n p : ℕ) (hp : 0 < p) (r : Fin (p / 2 + 1)) :
    (fiberModulusRat n p hp r).Monic :=
  (fiberModulus_monic n p hp r).map _

private theorem poleOrder_unsigned (n k : ℕ) (hk : k ∈ kernelPoleSet n) :
    poleOrder n (center n - unsignedPoleRadius n k) = poleOrder n k := by
  have hb := (kernel_pole_address_bounds n k hk).2
  unfold unsignedPoleRadius
  by_cases h : k ≤ center n
  · rw [Nat.sub_eq_zero_of_le h, zero_max, Nat.sub_sub_self h]
  · rw [Nat.sub_eq_zero_of_le (by omega : center n ≤ k), _root_.max_zero]
    have he : center n - (k - center n) = kernelReflectedPole n k := by
      simp only [center, kernelReflectedPole] at *
      omega
    rw [he, ← kernelPoleOrder_eq_poleOrder, kernel_pole_order_reflection,
      kernelPoleOrder_eq_poleOrder]

theorem fiberModulusRat_dvd_at_pole {n p : ℕ} {hp : 0 < p} {r : Fin (p / 2 + 1)}
    {k : ℕ} (hk : k ∈ poleFiber n p hp r) :
    (X - C ((unsignedPoleRadius n k : ℚ)^2)) ^ poleOrder n k ∣ fiberModulusRat n p hp r := by
  have hm : unsignedPoleRadius n k ∈ fiberSquaredRadii n p hp r := Finset.mem_image_of_mem _ hk
  have hh := Finset.dvd_prod_of_mem
    (fun s : ℕ => (X - C ((s : ℤ)^2)) ^ poleOrder n (center n - s)) hm
  rw [poleOrder_unsigned n k (Finset.mem_filter.mp hk).1] at hh
  have hq := (Polynomial.mapRingHom (Int.castRingHom ℚ)).map_dvd hh
  change ((X - C ((unsignedPoleRadius n k : ℤ)^2)) ^ poleOrder n k).map
    (Int.castRingHom ℚ) ∣ (fiberModulus n p hp r).map (Int.castRingHom ℚ) at hq
  simpa only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    map_pow, Int.coe_castRingHom, Int.cast_natCast, fiberModulusRat] using hq

private theorem unsignedRadius_sq (n k : ℕ) :
    (unsignedPoleRadius n k : ℚ)^2 = ((center n : ℚ) - k)^2 := by
  unfold unsignedPoleRadius
  by_cases hk : k ≤ center n
  · rw [Nat.sub_eq_zero_of_le hk, zero_max, Nat.cast_sub hk]
  · rw [Nat.sub_eq_zero_of_le (by omega : center n ≤ k), _root_.max_zero,
      Nat.cast_sub (by omega : center n ≤ k)]
    ring

/-- Convert a square-variable polynomial to the local physical coordinate at a pole. -/
def foldSquareTranslate (n k : ℕ) : ℚ[X] →+* ℚ[X] :=
  (taylorAlgHom (-(k : ℚ))).toRingHom.comp
    ((compRingHom (X + C (center n : ℚ))).comp (compRingHom (X^2)))

theorem foldSquareTranslate_apply (n k : ℕ) (F : ℚ[X]) :
    foldSquareTranslate n k F =
      taylor (-(k : ℚ)) ((F.comp (X^2)).comp (X+C (center n : ℚ))) := rfl

private theorem foldSquareTranslate_linear (n k : ℕ) :
    foldSquareTranslate n k (X - C ((unsignedPoleRadius n k : ℚ)^2)) =
      X * (X + C (2*((center n : ℚ) - k))) := by
  rw [foldSquareTranslate_apply, unsignedRadius_sq]
  simp only [sub_comp, X_comp, C_comp, pow_comp, map_sub, taylor_pow,
    map_add, taylor_X, taylor_C]
  have hc : (X : ℚ[X]) + C (-(k : ℚ)) + C (center n : ℚ) =
      X + C ((center n : ℚ)-k) := by
    rw [add_assoc, ← C_add, neg_add_eq_sub]
  rw [hc]
  simp only [map_pow, map_mul, map_ofNat]
  ring

/-- The contribution of selected original pole addresses is a linear map in
the polynomial tested against their principal parts. The variable here is
the square of the centered physical coordinate. -/
def squareMomentOn (n : ℕ) (S : Finset ℕ) : ℚ[X] →ₗ[ℚ] FourPolynomial where
  toFun F := ∑ k ∈ S, ∑ ℓ ∈ Icc 1 (poleOrder n k), poleMomentTerm n (F.comp (X^2)) 1 k ℓ
  map_add' F G := by
    unfold poleMomentTerm localPrincipal
    simp only [mul_one, add_comp, mul_add, map_add, localQuotient_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    unfold poleMomentTerm localPrincipal
    simp only [mul_one, mul_comp, C_comp]
    have move :
        C (normalization n) * numerator n * (C c * (F.comp (X^2)).comp (X + C (center n : ℚ))) =
          C c * (C (normalization n) * numerator n * (F.comp (X^2)).comp (X + C (center n : ℚ))) := by ring
    simp only [move, taylor_mul, taylor_C, localQuotient_C_mul, map_mul, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro ℓ _
    ring

theorem Hpow_eq_sum_squareMoments (n p : ℕ) (hp : 0 < p) (i j : Fin (fourRank n)) :
    Hpow n i j = ∑ r : Fin (p / 2 + 1),
      squareMomentOn n (poleFiber n p hp r) (X^i.val * X^j.val) := by
  have hwhole :
      Hpow n i j = ∑ k ∈ kernelPoleSet n, ∑ ℓ ∈ Icc 1 (poleOrder n k),
        poleMomentTerm n (X^(2*i.val)) (X^(2*j.val)) k ℓ := by
    rw [kernelPoleSet_eq_poleList]
    rfl
  rw [hwhole, sum_poleFiber n p hp]
  have hpoly : (((X : ℚ[X])^i.val * X^j.val).comp (X^2))*1 =
      X^(2*i.val)*X^(2*j.val) := by
    simp only [mul_one, mul_comp, pow_comp, X_comp, ← pow_mul]
  have hterm (k ℓ : ℕ) :
      poleMomentTerm n (X^(2*i.val)) (X^(2*j.val)) k ℓ =
        poleMomentTerm n (((X : ℚ[X])^i.val * X^j.val).comp (X^2)) 1 k ℓ := by
    simp only [poleMomentTerm, localPrincipal, hpoly]
  simp only [hterm, squareMomentOn, LinearMap.coe_mk, AddHom.coe_mk]

/-- At any of the addresses in the fiber, adding a multiple of its square
modulus leaves all principal Laurent coefficients unchanged. -/
theorem localPrincipal_squareModeq {n p : ℕ} {hp : 0 < p} {r : Fin (p / 2 + 1)}
    {k ℓ : ℕ} (hk : k ∈ poleFiber n p hp r) (hℓ : 1 ≤ ℓ) (hle : ℓ ≤ poleOrder n k) {F G : ℚ[X]}
    (hFG : fiberModulusRat n p hp r ∣ F-G) :
    localPrincipal n k ℓ (F.comp (X^2)) 1 =
      localPrincipal n k ℓ (G.comp (X^2)) 1 := by
  have hk' := (Finset.mem_filter.mp hk).1
  have hD : (taylor (-(k : ℚ)) (regularDenominator n k)).coeff 0 ≠ 0 := by
    rw [regularDenominator_eq_erase n k hk', ← kernelLocalCofactor]
    exact kernelLocalCofactor_ne_zero_coeff n k
  unfold localPrincipal
  simp only [mul_one]
  apply localQuotient_congruent_numerator _ hD
  have hRoot := fiberModulusRat_dvd_at_pole hk
  have hMap := (foldSquareTranslate n k).map_dvd (dvd_trans hRoot hFG)
  rw [map_pow] at hMap
  change (foldSquareTranslate n k (X - C ((unsignedPoleRadius n k : ℚ)^2)))^poleOrder n k ∣
      foldSquareTranslate n k (F-G) at hMap
  rw [foldSquareTranslate_linear] at hMap
  have hjet : X^poleOrder n k ∣ foldSquareTranslate n k (F-G) := by
    rw [mul_pow] at hMap
    exact dvd_trans (dvd_mul_right _ _) hMap
  simp only [taylor_mul, ← foldSquareTranslate_apply, ← mul_sub, ← map_sub]
  refine dvd_mul_of_dvd_right (dvd_trans ?_ hjet) _
  exact pow_dvd_pow _ (by omega)

theorem squareMomentOn_congr {n p : ℕ} {hp : 0 < p} {r : Fin (p / 2 + 1)}
    {F G : ℚ[X]} (h : fiberModulusRat n p hp r ∣ F - G) :
    squareMomentOn n (poleFiber n p hp r) F =
      squareMomentOn n (poleFiber n p hp r) G := by
  change (∑ k ∈ poleFiber n p hp r, ∑ ℓ ∈ Icc 1 (poleOrder n k),
      poleMomentTerm n (F.comp (X^2)) 1 k ℓ) =
    ∑ k ∈ poleFiber n p hp r, ∑ ℓ ∈ Icc 1 (poleOrder n k),
      poleMomentTerm n (G.comp (X^2)) 1 k ℓ
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro ℓ hℓ
  simp only [poleMomentTerm, localPrincipal_squareModeq hk (mem_Icc.mp hℓ).1 (mem_Icc.mp hℓ).2 h]

theorem squareMomentOn_modByMonic_mul (n p : ℕ) (hp : 0 < p) (r : Fin (p / 2 + 1))
    (F G : ℚ[X]) :
    squareMomentOn n (poleFiber n p hp r) (F*G) =
      squareMomentOn n (poleFiber n p hp r)
        ((F %ₘ fiberModulusRat n p hp r) * (G %ₘ fiberModulusRat n p hp r)) := by
  apply squareMomentOn_congr
  let B := fiberModulusRat n p hp r
  have hm (P : ℚ[X]) : B ∣ P-P %ₘ B := by
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  calc
    B ∣ (F-F %ₘ B)*G + (F %ₘ B)*(G-G %ₘ B) :=
      dvd_add (dvd_mul_of_dvd_left (hm F) _) (dvd_mul_of_dvd_right (hm G) _)
    _ = _ := by ring

/-- Number of local polynomial coordinates in a squared residue class. -/
def fiberDegree (n p : ℕ) (hp : 0 < p) (r : Fin (p / 2 + 1)) : ℕ :=
  (fiberModulusRat n p hp r).natDegree

theorem fiberDegree_eq_sum (n p : ℕ) (hp : 0 < p) (r : Fin (p / 2 + 1)) :
    fiberDegree n p hp r =
      ∑ s ∈ fiberSquaredRadii n p hp r, poleOrder n (center n - s) := by
  unfold fiberDegree fiberModulusRat
  rw [(fiberModulus_monic n p hp r).natDegree_map]
  unfold fiberModulus
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => (monic_X_sub_C _).pow _)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]

abbrev FoldedSlot (n p : ℕ) (hp : 0 < p) :=
  Σ r : Fin (p / 2 + 1), Fin (fiberDegree n p hp r)

def fiberBasisAt {n p : ℕ} {hp : 0 < p} (r : Fin (p / 2 + 1)) (shift : ℤ)
    (a : Fin (fiberDegree n p hp r)) : ℚ[X] :=
  (X - C (shift : ℚ)) ^ a.val

/-- Shift the monic remainder to the squared representative and read its coefficients. -/
def foldJetMatrixAt (n p : ℕ) (hp : 0 < p) (shifts : Fin (p / 2 + 1) → ℤ) :
    Matrix (Fin (fourRank n)) (FoldedSlot n p hp) ℚ :=
  fun i a => (taylor (shifts a.1 : ℚ) ((X^i.val) %ₘ fiberModulusRat n p hp a.1)).coeff a.2.val

theorem foldJetMatrixAt_int (n p : ℕ) (hp : 0 < p) (shifts : Fin (p / 2 + 1) → ℤ)
    (i : Fin (fourRank n)) (a : FoldedSlot n p hp) :
    ∃ z : ℤ, foldJetMatrixAt n p hp shifts i a = (z : ℚ) := by
  let Z : ℤ[X] := taylor (shifts a.1) ((X^i.val) %ₘ fiberModulus n p hp a.1)
  refine ⟨Z.coeff a.2.val, ?_⟩
  unfold foldJetMatrixAt
  have he : Z.map (Int.castRingHom ℚ) =
      taylor (shifts a.1 : ℚ) ((X^i.val) %ₘ fiberModulusRat n p hp a.1) := by
    simp only [Z, map_taylor, Int.coe_castRingHom,
      map_modByMonic _ (fiberModulus_monic n p hp a.1), Polynomial.map_pow, map_X, fiberModulusRat]
  rw [← he, coeff_map]
  rfl

theorem foldJetMatrixAt_integral (n p : ℕ) [Fact p.Prime] (hp : 0 < p) (shifts : Fin (p / 2 + 1) → ℤ)
    (i : Fin (fourRank n)) (a : FoldedSlot n p hp) :
    RatValAtLeast p 0 (foldJetMatrixAt n p hp shifts i a) := by
  obtain ⟨z, hz⟩ := foldJetMatrixAt_int n p hp shifts i a
  rw [hz]
  exact ratValAtLeast_intCast_iff.mpr (valAtLeast_intCast p z)

theorem foldJetMatrixAt_expand (n p : ℕ) (hp : 0 < p) (shifts : Fin (p / 2 + 1) → ℤ)
    (i : Fin (fourRank n)) (r : Fin (p / 2 + 1)) :
    ((X : ℚ[X])^i.val) %ₘ fiberModulusRat n p hp r =
      ∑ a : Fin (fiberDegree n p hp r), foldJetMatrixAt n p hp shifts i ⟨r,a⟩ • fiberBasisAt (hp := hp) r (shifts r) a := by
  let R := ((X : ℚ[X])^i.val) %ₘ fiberModulusRat n p hp r
  let x := (shifts r : ℚ)
  have hd : (taylor x R).degree < (fiberDegree n p hp r : WithBot ℕ) := by
    rw [degree_taylor, fiberDegree, ← degree_eq_natDegree (fiberModulusRat_monic n p hp r).ne_zero]
    exact degree_modByMonic_lt _ (fiberModulusRat_monic n p hp r)
  have hs := (Polynomial.sum_fin (fun j c => monomial j c) (fun j => monomial_zero_right _) hd).trans
    (Polynomial.sum_monomial_eq _)
  have he := congrArg (taylor (-x)) hs
  simp only [map_sum, taylor_monomial, taylor_taylor, neg_add_cancel, taylor_zero] at he
  simpa only [R, x, foldJetMatrixAt, fiberBasisAt, Polynomial.smul_eq_C_mul,
    sub_eq_add_neg, C_neg] using he.symm

/-- The actual polynomial-valued block for one folded square class. -/
def foldedMomentBlockAt (n p : ℕ) (hp : 0 < p) (shifts : Fin (p / 2 + 1) → ℤ) (r : Fin (p / 2 + 1)) :
    Matrix (Fin (fiberDegree n p hp r)) (Fin (fiberDegree n p hp r)) FourPolynomial :=
  fun a b => squareMomentOn n (poleFiber n p hp r) (fiberBasisAt (hp := hp) r (shifts r) a * fiberBasisAt (hp := hp) r (shifts r) b)

private theorem squareMomentOn_eq_jetSumAt (n p : ℕ) (hp : 0 < p) (shifts : Fin (p / 2 + 1) → ℤ)
    (i j : Fin (fourRank n)) (r : Fin (p / 2 + 1)) :
    squareMomentOn n (poleFiber n p hp r) (X^i.val * X^j.val) =
      ∑ a : Fin (fiberDegree n p hp r), ∑ b : Fin (fiberDegree n p hp r),
        MvPolynomial.C (foldJetMatrixAt n p hp shifts i ⟨r,a⟩) * foldedMomentBlockAt n p hp shifts r a b *
          MvPolynomial.C (foldJetMatrixAt n p hp shifts j ⟨r,b⟩) := by
  rw [squareMomentOn_modByMonic_mul n p hp r, foldJetMatrixAt_expand n p hp shifts i,
    foldJetMatrixAt_expand n p hp shifts j, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [foldedMomentBlockAt, smul_mul_assoc, mul_smul_comm, map_smul, MvPolynomial.smul_eq_C_mul]
  ring

theorem Hpow_eq_foldJet_mul_blockDiagonalAt (n p : ℕ) (hp : 0 < p) (shifts : Fin (p / 2 + 1) → ℤ) :
    Hpow n = (foldJetMatrixAt n p hp shifts).map MvPolynomial.C *
      Matrix.blockDiagonal' (foldedMomentBlockAt n p hp shifts) *
      ((foldJetMatrixAt n p hp shifts).map MvPolynomial.C).transpose := by
  apply Matrix.ext
  intro i j
  rw [Hpow_eq_sum_squareMoments n p hp i j]
  simp_rw [squareMomentOn_eq_jetSumAt n p hp shifts i j]
  symm
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_sigma, Finset.sum_eq_single r]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro s _ hrs
    apply Finset.sum_eq_zero
    intro b _
    simp [Matrix.blockDiagonal'_apply_ne, Ne.symm hrs]
  · simp


abbrev fiberBasis {n p : ℕ} {hp : 0 < p} (r : Fin (p / 2 + 1))
    (a : Fin (fiberDegree n p hp r)) : ℚ[X] :=
  fiberBasisAt (hp := hp) r ((r.val : ℤ)^2) a

abbrev foldJetMatrix (n p : ℕ) (hp : 0 < p) :=
  foldJetMatrixAt n p hp fun r => (r.val : ℤ)^2

abbrev foldedMomentBlock (n p : ℕ) (hp : 0 < p) :=
  foldedMomentBlockAt n p hp fun r => (r.val : ℤ)^2

theorem Hpow_eq_foldJet_mul_blockDiagonal (n p : ℕ) (hp : 0 < p) :
    Hpow n = (foldJetMatrix n p hp).map MvPolynomial.C *
      Matrix.blockDiagonal' (foldedMomentBlock n p hp) *
      ((foldJetMatrix n p hp).map MvPolynomial.C).transpose :=
  Hpow_eq_foldJet_mul_blockDiagonalAt n p hp fun r => (r.val : ℤ)^2

end OddZetaFour.G46.Arithmetic

