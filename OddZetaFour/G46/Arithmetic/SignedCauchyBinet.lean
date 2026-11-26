import OddZetaSix.SixFolded

/-! Coefficientwise signed Cauchy–Binet bounds for rational polynomial matrices. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Finset OddZetaSix
open scoped BigOperators

/-- A rational valuation floor with the value at zero treated as infinite. -/
def RatValAtLeast (p : ℕ) (a : ℚ) (x : ℚ) : Prop :=
  x = 0 ∨ a ≤ (padicValRat p x : ℚ)

/-- A coefficientwise floor uses the zero-safe convention at every coefficient. -/
def GaussAtLeast {σ : Type*} (p : ℕ) (a : ℚ) (F : MvPolynomial σ ℚ) : Prop :=
  ∀ m, RatValAtLeast p a (F.coeff m)

theorem ratValAtLeast_intCast_iff {p : ℕ} {a : ℤ} {x : ℚ} :
    RatValAtLeast p (a : ℚ) x ↔ ValAtLeast p a x := by
  unfold RatValAtLeast ValAtLeast
  exact or_congr_right Int.cast_le

theorem ratValAtLeast_zero (p : ℕ) (a : ℚ) : RatValAtLeast p a 0 :=
  Or.inl rfl

theorem ratValAtLeast_of_ne_zero {p : ℕ} {a x : ℚ}
    (hx : RatValAtLeast p a x) (h : x ≠ 0) : a ≤ (padicValRat p x : ℚ) :=
  hx.resolve_left h

theorem ratValAtLeast_mono {p : ℕ} {a b x : ℚ}
    (hx : RatValAtLeast p a x) (hab : b ≤ a) : RatValAtLeast p b x :=
  hx.elim Or.inl (fun h => Or.inr (hab.trans h))

theorem ratValAtLeast_mul {p : ℕ} [Fact p.Prime] {a b x y : ℚ}
    (hx : RatValAtLeast p a x) (hy : RatValAtLeast p b y) :
    RatValAtLeast p (a + b) (x * y) := by
  by_cases hx0 : x = 0
  · simp [hx0, ratValAtLeast_zero]
  by_cases hy0 : y = 0
  · simp [hy0, ratValAtLeast_zero]
  right
  rw [padicValRat.mul hx0 hy0, Int.cast_add]
  exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0)

private theorem ratValAtLeast_neg {p : ℕ} {a x : ℚ}
    (hx : RatValAtLeast p a x) : RatValAtLeast p a (-x) := by
  rcases hx with rfl | hx
  · simp [ratValAtLeast_zero]
  · exact Or.inr (by simpa using hx)

private theorem ratValAtLeast_ceil_iff {p : ℕ} {a x : ℚ} :
    RatValAtLeast p a x ↔ ValAtLeast p ⌈a⌉ x :=
  or_congr_right Int.ceil_le.symm

theorem ratValAtLeast_add {p : ℕ} [Fact p.Prime] {a x y : ℚ}
    (hx : RatValAtLeast p a x) (hy : RatValAtLeast p a y) :
    RatValAtLeast p a (x + y) :=
  ratValAtLeast_ceil_iff.mpr
    (valAtLeast_add (ratValAtLeast_ceil_iff.mp hx) (ratValAtLeast_ceil_iff.mp hy))

private theorem ratValAtLeast_sum {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (a : ℚ) (hf : ∀ i ∈ s, RatValAtLeast p a (f i)) :
    RatValAtLeast p a (∑ i ∈ s, f i) := by
  exact ratValAtLeast_ceil_iff.mpr
    (valAtLeast_sum s f ⌈a⌉ (fun i hi => ratValAtLeast_ceil_iff.mp (hf i hi)))

theorem gaussAtLeast_zero {σ : Type*} (p : ℕ) (a : ℚ) :
    GaussAtLeast p a (0 : MvPolynomial σ ℚ) := fun m => by
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact ratValAtLeast_zero p a

theorem gaussAtLeast_mono {σ : Type*} {p : ℕ} {a b : ℚ}
    {F : MvPolynomial σ ℚ} (hF : GaussAtLeast p a F) (hab : b ≤ a) :
    GaussAtLeast p b F :=
  fun m => ratValAtLeast_mono (hF m) hab

theorem gaussAtLeast_C {σ : Type*} {p : ℕ} {a x : ℚ}
    (hx : RatValAtLeast p a x) : GaussAtLeast p a (MvPolynomial.C x : MvPolynomial σ ℚ) := by
  classical
  intro m
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hx
  · exact ratValAtLeast_zero p a

theorem gaussAtLeast_C_iff {σ : Type*} {p : ℕ} {a x : ℚ} :
    GaussAtLeast p a (MvPolynomial.C x : MvPolynomial σ ℚ) ↔ RatValAtLeast p a x := by
  constructor
  · intro h
    simpa using h 0
  · exact gaussAtLeast_C

private theorem gaussAtLeast_one {σ : Type*} (p : ℕ) [Fact p.Prime] :
    GaussAtLeast p 0 (1 : MvPolynomial σ ℚ) := by
  simpa using (gaussAtLeast_C (σ := σ) (ratValAtLeast_intCast_iff.mpr (valAtLeast_one p)))

theorem gaussAtLeast_X {σ : Type*} (p : ℕ) [Fact p.Prime] (i : σ) :
    GaussAtLeast p 0 (MvPolynomial.X i : MvPolynomial σ ℚ) := by
  classical
  intro m
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
  split_ifs
  · exact ratValAtLeast_intCast_iff.mpr (valAtLeast_one p)
  · exact ratValAtLeast_zero p 0

theorem gaussAtLeast_mul {σ : Type*} {p : ℕ} [Fact p.Prime] {a b : ℚ}
    {F G : MvPolynomial σ ℚ} (hF : GaussAtLeast p a F) (hG : GaussAtLeast p b G) :
    GaussAtLeast p (a + b) (F * G) := by
  classical
  intro m
  rw [MvPolynomial.coeff_mul]
  exact ratValAtLeast_sum _ _ _ (fun x _ => ratValAtLeast_mul (hF x.1) (hG x.2))

theorem gaussAtLeast_sum {σ ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → MvPolynomial σ ℚ) (a : ℚ)
    (hf : ∀ i ∈ s, GaussAtLeast p a (f i)) :
    GaussAtLeast p a (∑ i ∈ s, f i) := by
  intro m
  rw [MvPolynomial.coeff_sum]
  exact ratValAtLeast_sum s (fun i => (f i).coeff m) a (fun i hi => hf i hi m)

/-- All affine coordinates, including the constant coordinate, share the floor. -/
theorem gaussAtLeast_affine {σ : Type*} [Fintype σ] {p : ℕ} [Fact p.Prime]
    {a c : ℚ} (x : σ → ℚ) (hc : RatValAtLeast p a c)
    (hx : ∀ i, RatValAtLeast p a (x i)) :
    GaussAtLeast p a (MvPolynomial.C c + ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i) := by
  classical
  have hsum := gaussAtLeast_sum univ (fun i => MvPolynomial.C (x i) * MvPolynomial.X i) a
    (fun i _ => by simpa using gaussAtLeast_mul (gaussAtLeast_C (hx i)) (gaussAtLeast_X p i))
  intro m
  rw [show (MvPolynomial.C c + ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i).coeff m =
      (MvPolynomial.C c).coeff m + (∑ i, MvPolynomial.C (x i) * MvPolynomial.X i).coeff m by simp]
  exact ratValAtLeast_add (gaussAtLeast_C (σ := σ) hc m) (hsum m)

private theorem gaussAtLeast_prod {σ ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → MvPolynomial σ ℚ) (a : ι → ℚ)
    (hf : ∀ i ∈ s, GaussAtLeast p (a i) (f i)) :
    GaussAtLeast p (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussAtLeast_one (σ := σ) p
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact gaussAtLeast_mul (hf i (mem_insert_self _ _))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem gaussAtLeast_det_separable {σ : Type*} {p h : ℕ} [Fact p.Prime]
    (W : Matrix (Fin h) (Fin h) (MvPolynomial σ ℚ))
    (u v : Fin h → ℚ) (hW : ∀ i j, GaussAtLeast p (u i + v j) (W i j)) :
    GaussAtLeast p ((∑ i, u i) + ∑ j, v j) W.det := by
  rw [Matrix.det_apply]
  apply gaussAtLeast_sum
  intro τ _
  have hprod := gaussAtLeast_prod (univ : Finset (Fin h))
    (fun i => W (τ i) i) (fun i => u (τ i) + v i) (fun _ _ => hW _ _)
  rw [Finset.sum_add_distrib, Equiv.sum_comp τ u] at hprod
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul]
    intro m
    rw [MvPolynomial.coeff_neg]
    exact ratValAtLeast_neg (hprod m)

private theorem sum_subsetEmb {h m : ℕ} (I : Finset (Fin m)) (hI : I.card = h)
    (f : Fin m → ℚ) : (∑ i : Fin h, f (subsetEmb I hI i)) = ∑ i ∈ I, f i := by
  have hImage : univ.image (subsetEmb I hI) = I := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change u ∈ Set.range (subsetEmb I hI) ↔ u ∈ I
    rw [subsetEmb, Finset.range_orderEmbOfFin]
    rfl
  conv_rhs => rw [← hImage]
  rw [Finset.sum_image (fun _ _ _ _ he => (subsetEmb I hI).injective he)]

private theorem det_two_sided {R : Type*} [CommRing R] {h m : ℕ}
    (Y : Matrix (Fin h) (Fin m) R) (W : Matrix (Fin m) (Fin m) R) :
    (Y * W * Y.transpose).det =
      ∑ I ∈ ((univ : Finset (Fin m)).powersetCard h).attach,
        ∑ J ∈ ((univ : Finset (Fin m)).powersetCard h).attach,
          ((Y.submatrix id (subsetEmb I.1 (mem_powersetCard.mp I.2).2)).det *
            (Y.submatrix id (subsetEmb J.1 (mem_powersetCard.mp J.2).2)).det) *
          (W.submatrix (subsetEmb I.1 (mem_powersetCard.mp I.2).2)
            (subsetEmb J.1 (mem_powersetCard.mp J.2).2)).det := by
  rw [Matrix.mul_assoc, cauchy_binet_det_mul]
  apply Finset.sum_congr rfl
  intro I _
  have hs : (W * Y.transpose).submatrix (subsetEmb I.1 (mem_powersetCard.mp I.2).2) id =
      W.submatrix (subsetEmb I.1 (mem_powersetCard.mp I.2).2) id * Y.transpose := by
    ext i j
    rfl
  rw [hs, cauchy_binet_det_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [show (W.submatrix (subsetEmb I.1 (mem_powersetCard.mp I.2).2) id).submatrix
      id (subsetEmb J.1 (mem_powersetCard.mp J.2).2) =
      W.submatrix (subsetEmb I.1 (mem_powersetCard.mp I.2).2)
        (subsetEmb J.1 (mem_powersetCard.mp J.2).2) from rfl]
  rw [show Y.transpose.submatrix (subsetEmb J.1 (mem_powersetCard.mp J.2).2) id =
      (Y.submatrix id (subsetEmb J.1 (mem_powersetCard.mp J.2).2)).transpose from rfl,
    Matrix.det_transpose]
  ring

/-- The two active minors may supply additional signed floors. Off-block zero
entries satisfy the hypothesis for every choice of slot floors. -/
theorem gaussAtLeast_signedCauchyBinet_of_minors
    {σ : Type*} {p h m : ℕ} [Fact p.Prime]
    (Y : Matrix (Fin h) (Fin m) ℚ)
    (W : Matrix (Fin m) (Fin m) (MvPolynomial σ ℚ))
    (s : Fin m → ℚ) (K : ℚ)
    (hW : ∀ i j, GaussAtLeast p ((s i + s j) / 2) (W i j))
    (hY : ∀ (I : Finset (Fin m)) (hI : I.card = h),
      RatValAtLeast p ((K - ∑ i ∈ I, s i) / 2) (Y.submatrix id (subsetEmb I hI)).det) :
    GaussAtLeast p K (Y.map MvPolynomial.C * W * (Y.map MvPolynomial.C).transpose).det := by
  rw [det_two_sided]
  apply gaussAtLeast_sum
  intro I _
  apply gaussAtLeast_sum
  intro J _
  let i := subsetEmb I.1 (mem_powersetCard.mp I.2).2
  let j := subsetEmb J.1 (mem_powersetCard.mp J.2).2
  have hsub (A : Finset (Fin m)) (hA : A.card = h) :
      ((Y.map (MvPolynomial.C : ℚ →+* MvPolynomial σ ℚ)).submatrix id (subsetEmb A hA)).det =
        MvPolynomial.C (Y.submatrix id (subsetEmb A hA)).det := by
    change ((MvPolynomial.C : ℚ →+* MvPolynomial σ ℚ).mapMatrix
      (Y.submatrix id (subsetEmb A hA))).det = _
    rw [← RingHom.map_det]
  rw [hsub, hsub]
  have hi := gaussAtLeast_C (σ := σ) (hY I.1 (mem_powersetCard.mp I.2).2)
  have hj := gaussAtLeast_C (σ := σ) (hY J.1 (mem_powersetCard.mp J.2).2)
  have hWi (x y : Fin h) : GaussAtLeast p (s (i x) / 2 + s (j y) / 2)
      ((W.submatrix i j) x y) := by
    change GaussAtLeast p (s (i x) / 2 + s (j y) / 2) (W (i x) (j y))
    rw [show s (i x) / 2 + s (j y) / 2 = (s (i x) + s (j y)) / 2 by ring]
    exact hW (i x) (j y)
  have hw := gaussAtLeast_det_separable (W.submatrix i j)
    (fun x => s (i x) / 2) (fun y => s (j y) / 2) hWi
  simp only [← Finset.sum_div] at hw
  rw [sum_subsetEmb, sum_subsetEmb] at hw
  convert gaussAtLeast_mul (gaussAtLeast_mul hi hj) hw using 1
  ring

theorem ratValAtLeast_det_separable {p h : ℕ} [Fact p.Prime]
    (A : Matrix (Fin h) (Fin h) ℚ) (u v : Fin h → ℚ)
    (hA : ∀ i j, RatValAtLeast p (u i + v j) (A i j)) :
    RatValAtLeast p ((∑ i, u i) + ∑ j, v j) A.det := by
  apply (gaussAtLeast_C_iff (σ := Unit)).mp
  rw [RingHom.map_det]
  exact gaussAtLeast_det_separable
    ((MvPolynomial.C : ℚ →+* MvPolynomial Unit ℚ).mapMatrix A)
    u v (fun i j => gaussAtLeast_C (hA i j))

theorem ratValAtLeast_det_of_entries {p h : ℕ} [Fact p.Prime]
    (A : Matrix (Fin h) (Fin h) ℚ) (hA : ∀ i j, RatValAtLeast p 0 (A i j)) :
    RatValAtLeast p 0 A.det := by
  simpa using ratValAtLeast_det_separable A (fun _ => 0) (fun _ => 0)
    (fun i j => by simpa using hA i j)

/-- Every h-slot sum dominates K, so p-integral coefficient matrices cannot lower
the signed K-bound in Cauchy–Binet. -/
theorem gaussAtLeast_signedCauchyBinet {σ : Type*} {p h m : ℕ} [Fact p.Prime]
    (Y : Matrix (Fin h) (Fin m) ℚ)
    (W : Matrix (Fin m) (Fin m) (MvPolynomial σ ℚ))
    (s : Fin m → ℚ) (K : ℚ)
    (hW : ∀ i j, GaussAtLeast p ((s i + s j) / 2) (W i j))
    (hY : ∀ i j, RatValAtLeast p 0 (Y i j))
    (hK : ∀ I : Finset (Fin m), I.card = h → K ≤ ∑ i ∈ I, s i) :
    GaussAtLeast p K (Y.map MvPolynomial.C * W * (Y.map MvPolynomial.C).transpose).det := by
  apply gaussAtLeast_signedCauchyBinet_of_minors Y W s K hW
  intro I hI
  exact ratValAtLeast_mono (ratValAtLeast_det_of_entries (Y.submatrix id (subsetEmb I hI))
    (fun i j => hY i (subsetEmb I hI j))) (by have := hK I hI; linarith)

/-- The minimum of the sums over all choices of h distinct slots. -/
def leastSlotSum {h m : ℕ} (hm : h ≤ m) (s : Fin m → ℚ) : ℚ :=
  ((univ : Finset (Fin m)).powersetCard h).inf'
    (powersetCard_nonempty.mpr (by simpa using hm)) (fun I => ∑ i ∈ I, s i)

theorem gaussAtLeast_signedCauchyBinet_leastSlots {σ : Type*} {p h m : ℕ} [Fact p.Prime]
    (Y : Matrix (Fin h) (Fin m) ℚ)
    (W : Matrix (Fin m) (Fin m) (MvPolynomial σ ℚ))
    (s : Fin m → ℚ) (hm : h ≤ m)
    (hW : ∀ i j, GaussAtLeast p ((s i + s j) / 2) (W i j))
    (hY : ∀ i j, RatValAtLeast p 0 (Y i j)) :
    GaussAtLeast p (leastSlotSum hm s)
      (Y.map MvPolynomial.C * W * (Y.map MvPolynomial.C).transpose).det := by
  apply gaussAtLeast_signedCauchyBinet Y W s _ hW hY
  intro I hI
  exact Finset.inf'_le _ (mem_powersetCard.mpr ⟨I.subset_univ, hI⟩)

theorem threshold_le_slotSum {m : ℕ} (I : Finset (Fin m)) (s : Fin m → ℚ) (threshold : ℚ) :
    (I.card : ℚ) * threshold - ∑ i, max 0 (threshold - s i) ≤ ∑ i ∈ I, s i := by
  have hpoint (i : Fin m) : threshold - max 0 (threshold - s i) ≤ s i := by
    linarith only [le_max_right 0 (threshold - s i)]
  have hsum := Finset.sum_le_sum (s := I) (fun i _ => hpoint i)
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hIC := Finset.sum_le_sum_of_subset_of_nonneg I.subset_univ
    (f := fun i => max 0 (threshold - s i)) (fun i _ _ => le_max_left _ _)
  linarith

theorem threshold_le_leastSlotSum {h m : ℕ} (hm : h ≤ m) (s : Fin m → ℚ) (threshold : ℚ) :
    (h : ℚ) * threshold - ∑ i, max 0 (threshold - s i) ≤ leastSlotSum hm s := by
  apply Finset.le_inf'
  intro I hI
  simpa only [(mem_powersetCard.mp hI).2] using threshold_le_slotSum I s threshold

/-- The threshold dual also absorbs a row loss and fixed slot-wise gains in
every interpolation minor. The gains may come from changing the jet scale. -/
theorem gaussAtLeast_signedCauchyBinet_threshold
    {σ : Type*} {p h m : ℕ} [Fact p.Prime]
    (Y : Matrix (Fin h) (Fin m) ℚ)
    (W : Matrix (Fin m) (Fin m) (MvPolynomial σ ℚ))
    (s gain : Fin m → ℚ) (rowLoss threshold : ℚ)
    (hW : ∀ i j, GaussAtLeast p ((s i + s j) / 2) (W i j))
    (hY : ∀ (I : Finset (Fin m)) (hI : I.card = h),
      RatValAtLeast p ((∑ i ∈ I, gain i) / 2 - rowLoss)
        (Y.submatrix id (subsetEmb I hI)).det) :
    GaussAtLeast p ((h : ℚ) * threshold - (∑ i, max 0 (threshold - (s i + gain i))) - 2 * rowLoss)
      (Y.map MvPolynomial.C * W * (Y.map MvPolynomial.C).transpose).det := by
  apply gaussAtLeast_signedCauchyBinet_of_minors Y W s _ hW
  intro I hI
  apply ratValAtLeast_mono (hY I hI)
  have ht := threshold_le_slotSum I (fun i => s i + gain i) threshold
  simp only [hI, Finset.sum_add_distrib] at ht
  linarith

/-- The fold cuts a per-class minimum by the excess of its count over q. -/
theorem min_le_min_add_excess (a k q : ℚ) :
    min a k ≤ min a q + max 0 (k - q) := by
  rcases le_total a q with h | h
  · rw [min_eq_left h]
    linarith only [min_le_left a k, le_max_left 0 (k - q)]
  · rw [min_eq_right h]
    linarith only [min_le_right a k, le_max_right 0 (k - q)]

/-- An entry bound by the smaller of its jet degree and row factorial layer
yields the signed short-window fold with a fixed q and threshold. -/
theorem gaussAtLeast_signedCauchyBinet_folded
    {σ : Type*} {p h m : ℕ} [Fact p.Prime]
    (Y : Matrix (Fin h) (Fin m) ℚ)
    (W : Matrix (Fin m) (Fin m) (MvPolynomial σ ℚ))
    (s a : Fin m → ℚ) (k : Fin h → ℚ) (q threshold : ℚ)
    (hW : ∀ i j, GaussAtLeast p ((s i + s j) / 2) (W i j))
    (hY : ∀ i j, RatValAtLeast p (-min (a j) (k i)) (Y i j)) :
    GaussAtLeast p ((h : ℚ) * threshold -
      (∑ i, max 0 (threshold - (s i - 2 * min (a i) q))) -
      2 * ∑ i, max 0 (k i - q))
      (Y.map MvPolynomial.C * W * (Y.map MvPolynomial.C).transpose).det := by
  have hh := gaussAtLeast_signedCauchyBinet_threshold Y W s
    (fun i => -2 * min (a i) q) (∑ i, max 0 (k i - q)) threshold hW
  have hm : ∀ (I : Finset (Fin m)) (hI : I.card = h),
      RatValAtLeast p ((∑ i ∈ I, -2 * min (a i) q) / 2 - ∑ i, max 0 (k i - q))
        (Y.submatrix id (subsetEmb I hI)).det := by
    intro I hI
    let e := subsetEmb I hI
    have hentry (i j : Fin h) :
        RatValAtLeast p (-max 0 (k i - q) + -min (a (e j)) q)
          ((Y.submatrix id e) i j) :=
      ratValAtLeast_mono (hY i (e j)) (by
        linarith only [min_le_min_add_excess (a (e j)) (k i) q])
    have hhI := ratValAtLeast_det_separable (Y.submatrix id e)
      (fun i => -max 0 (k i - q)) (fun j => -min (a (e j)) q) hentry
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at hhI ⊢
    dsimp only [e] at hhI
    rw [sum_subsetEmb I hI (fun j => min (a j) q)] at hhI
    convert hhI using 1
    ring
  simpa only [sub_eq_add_neg, neg_mul] using hh hm

/-- The rational signed entry floor of the unscaled Taylor jet. -/
theorem ratValAtLeast_evenBasis_taylor (p : ℕ) [Fact p.Prime]
    (i : ℕ) (hi : 2 * i < p ^ 2) (x : ℤ) (a : ℕ) :
    RatValAtLeast p (-min (a : ℚ) ((2 * i / p : ℕ) : ℚ))
      (taylorCoeff (evenBasis i) (x : ℚ) a) := by
  by_cases hzero : taylorCoeff (evenBasis i) (x : ℚ) a = 0
  · exact Or.inl hzero
  right
  have hval := padicValRat_p_pow_evenBasis_taylor_ge p i hi x a hzero
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [padicValRat.mul (pow_ne_zero _ hp0) hzero, padicValRat.pow,
    padicValRat.self (Fact.out : p.Prime).one_lt, mul_one] at hval
  have hv : -min (a : ℤ) ((2 * i / p : ℕ) : ℤ) ≤
      padicValRat p (taylorCoeff (evenBasis i) (x : ℚ) a) := by omega
  exact_mod_cast hv


end OddZetaFour.G46.Arithmetic

