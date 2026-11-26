import OddZetaSix.B40a.Padic.Hermite
import OddZetaSix.SixGateLocal

/-! Hermite interpolation for varying lengths of the selected continuous jets. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem foldedSquares_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun r : Fin ((p - 1) / 2 + 1) => (r.val : ZMod p)^2) := by
  have hp := (Fact.out : p.Prime).two_le
  intro r s H
  have hr := r.isLt
  have hs := s.isLt
  have hrp : r.val < p := by omega
  have hsp : s.val < p := by omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with h | h
  · have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hrp, ZMod.val_natCast_of_lt hsp] at hv
    exact Fin.ext hv
  · have hsum : r.val + s.val < p := by omega
    have hz : ((r.val + s.val : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, h, neg_add_cancel]
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hsum, ZMod.val_zero] at hv
    apply Fin.ext
    omega

theorem double_foldedNode_ne_zero (p r : ℕ) [Fact p.Prime]
    (hr : 0 < r) (hbound : r ≤ (p-1)/2) :
    2 * (r : ZMod p) ≠ 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have ht : 2*r < p := by omega
  intro hz
  have hz' : ((2*r : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2*r) ht)
    ((ZMod.natCast_eq_zero_iff _ _).mp hz')

/-- Varying jet lengths still give exactly the sum of the local degrees. -/
theorem poly_zero_of_varying_square_jets {K ι : Type*} [Field K] [Fintype ι]
    (x : ι → K) (m : ι → ℕ)
    (hSq : Function.Injective (fun r => (x r)^2))
    (hTwo : ∀ r, 0 < m r → 2*x r ≠ 0)
    (P : K[X]) (hd : P.natDegree < ∑ r, m r)
    (hj : ∀ r j, j < m r → (taylor (x r) (P.comp (X^2))).coeff j = 0) : P = 0 := by
  classical
  by_contra hP
  have hcop : Set.Pairwise ((univ : Finset ι) : Set ι)
      (fun r s => IsCoprime ((X-C ((x r)^2))^m r) ((X-C ((x s)^2))^m s)) := by
    intro r _ s _ hne
    exact (Polynomial.pairwise_coprime_X_sub_C hSq hne).pow
  have hdiv : (∏ r, (X-C ((x r)^2))^m r) ∣ P := by
    apply Finset.prod_dvd_of_coprime hcop
    intro r _
    by_cases hr : m r = 0
    · simp [hr]
    · exact OddZetaSix.B40a.pow_dvd_of_square_jets P
        (hTwo r (Nat.pos_of_ne_zero hr)) (m r) (hj r)
  have hdeg : (∏ r, (X-C ((x r)^2))^m r).natDegree = ∑ r, m r := by
    rw [natDegree_prod_of_monic _ _ (fun r _ => (monic_X_sub_C _).pow _)]
    simp_rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
  exact (not_le_of_gt hd) (hdeg ▸ Polynomial.natDegree_le_of_dvd hdiv hP)

def varyingJetIndex {ι : Type*} [Fintype ι] (m : ι → ℕ) {h : ℕ}
    (hc : (∑ r, m r) = h) : (Σ r, Fin (m r)) ≃ Fin h :=
  Fintype.equivFinOfCardEq (by simpa [Fintype.card_sigma] using hc)

def varyingMonomialJets {K ι : Type*} [CommRing K] [Fintype ι]
    (x : ι → K) (m : ι → ℕ) {h : ℕ} (hc : (∑ r, m r) = h) :
    Matrix (Fin h) (Fin h) K := fun i j =>
  let r := (varyingJetIndex m hc).symm j
  (taylor (x r.1) (X^(2*i.val))).coeff r.2.val

theorem varyingMonomialJets_det_ne_zero {K ι : Type*} [Field K] [Fintype ι]
    (x : ι → K) (m : ι → ℕ) {h : ℕ} (hc : (∑ r, m r) = h) (hh : 0 < h)
    (hSq : Function.Injective (fun r => (x r)^2))
    (hTwo : ∀ r, 0 < m r → 2*x r ≠ 0) :
    (varyingMonomialJets x m hc).det ≠ 0 := by
  let V := varyingMonomialJets x m hc
  intro hV
  have hVT : V.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hV
  obtain ⟨c,hc0,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hVT
  let P : K[X] := ∑ i : Fin h, C (c i) * X^i.val
  have hPdeg : P.natDegree < h := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hh, ?_⟩
    intro i _
    exact (natDegree_C_mul_le _ _).trans_lt (by simp)
  have hPjets (r : ι) (a : ℕ) (ha : a < m r) :
      (taylor (x r) (P.comp (X^2))).coeff a = 0 := by
    have hrow := congrFun hker (varyingJetIndex m hc ⟨r, ⟨a,ha⟩⟩)
    have he : (varyingJetIndex m hc).symm (varyingJetIndex m hc ⟨r, ⟨a,ha⟩⟩) =
        (⟨r, ⟨a,ha⟩⟩ : Σ r, Fin (m r)) := Equiv.symm_apply_apply _ _
    have he' := congrArg (fun j : Σ r, Fin (m r) => j.2.val) he
    change ((varyingJetIndex m hc).symm (varyingJetIndex m hc ⟨r, ⟨a,ha⟩⟩)).2.val = a at he'
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      V,varyingMonomialJets,he,he'] at hrow
    simp only [P,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,← pow_mul,
      map_sum,taylor_mul,taylor_C,finsetSum_coeff,coeff_C_mul]
    simpa only [mul_comm] using hrow
  have hzero := poly_zero_of_varying_square_jets x m hSq hTwo P (hc.symm ▸ hPdeg) hPjets
  apply hc0
  funext i
  have hi := congrArg (fun p : K[X] => p.coeff i.val) hzero
  simp only [P,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Polynomial.coeff_zero] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro b _ hb
    have hne : i.val ≠ b.val := fun h => hb (Fin.ext h.symm)
    simp [hne]
  · simp

theorem varyingMonomialJets_mem {ι : Type*} [Fintype ι]
    (p : ℕ) [Fact p.Prime] (x : ι → ℚ) (m : ι → ℕ) {h : ℕ} (hc : (∑ r, m r) = h)
    (hx : ∀ r, x r ∈ sixGateIntegralRing p) (i j : Fin h) :
    varyingMonomialJets x m hc i j ∈ sixGateIntegralRing p := by
  unfold varyingMonomialJets
  exact (polyInSubring_taylor (polyInSubring_pow polyInSubring_X _) (hx _)) _

theorem varyingMonomialJets_rat_cast {ι : Type*} [Fintype ι]
    (p : ℕ) [Fact p.Prime] (x : ι → ℚ) (m : ι → ℕ) {h : ℕ} (hc : (∑ r, m r) = h)
    (hx : ∀ r, x r ∈ sixGateIntegralRing p) (i j : Fin h) :
    ((varyingMonomialJets x m hc i j : ℚ) : ZMod p) =
      varyingMonomialJets (fun r => (x r : ZMod p)) m hc i j := by
  simp only [varyingMonomialJets,taylor_X_pow,coeff_X_add_C_pow]
  rw [sixGateIntegralRing_cast_mul p ((sixGateIntegralRing p).pow_mem (hx _) _)
    (natCast_mem _ _), sixGateIntegralRing_cast_pow p (hx _), Rat.cast_natCast]

theorem varyingMonomialJets_det_unit {ι : Type*} [Fintype ι]
    (p : ℕ) [Fact p.Prime] (x : ι → ℚ) (m : ι → ℕ) {h : ℕ} (hc : (∑ r, m r) = h)
    (hh : 0 < h) (hx : ∀ r, x r ∈ sixGateIntegralRing p)
    (hSq : Function.Injective (fun r => (x r : ZMod p)^2))
    (hTwo : ∀ r, 0 < m r → 2*(x r : ZMod p) ≠ 0) :
    let d := (varyingMonomialJets x m hc).det
    d ≠ 0 ∧ padicValRat p d = 0 := by
  let S := sixGateIntegralRing p
  let V : Matrix (Fin h) (Fin h) S :=
    fun i j => ⟨varyingMonomialJets x m hc i j, varyingMonomialJets_mem p x m hc hx i j⟩
  have hsub : S.subtype.mapMatrix V = varyingMonomialJets x m hc := rfl
  have hred : (sixGateReduction p).mapMatrix V =
      varyingMonomialJets (fun r => (x r : ZMod p)) m hc := by
    apply Matrix.ext
    exact varyingMonomialJets_rat_cast p x m hc hx
  have hu : sixGateReduction p V.det ≠ 0 := by
    rw [RingHom.map_det,hred]
    exact varyingMonomialJets_det_ne_zero _ m hc hh hSq hTwo
  have hunit := (sixGateReduction_ne_zero_iff _ _).mp hu
  change S.subtype V.det ≠ 0 ∧ padicValRat p (S.subtype V.det) = 0 at hunit
  rwa [RingHom.map_det,hsub] at hunit

end OddZetaFour.G46.Padic


