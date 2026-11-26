import OddZetaSix.SixGateLocal

/-! Local-ring determinant transfer for the selected Hermite basis. -/

noncomputable section
open OddZetaSix
open scoped BigOperators Matrix

namespace OddZetaFour.G46.Padic

def IntegralMatrix {ι κ : Type*} (p : ℕ) [Fact p.Prime] (A : Matrix ι κ ℚ) : Prop :=
  ∀ i j, A i j ∈ sixGateIntegralRing p

theorem IntegralMatrix.multiply {ι κ τ : Type*} [Fintype κ]
    {p : ℕ} [Fact p.Prime] {A : Matrix ι κ ℚ} {B : Matrix κ τ ℚ}
    (hA : IntegralMatrix p A) (hB : IntegralMatrix p B) :
    IntegralMatrix p (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact (sixGateIntegralRing p).sum_mem fun k _ =>
    (sixGateIntegralRing p).mul_mem (hA _ _) (hB _ _)

theorem IntegralMatrix.transpose {ι κ : Type*} {p : ℕ} [Fact p.Prime]
    {A : Matrix ι κ ℚ} (hA : IntegralMatrix p A) :
    IntegralMatrix p A.transpose := fun i j => hA j i

theorem det_unit_of_reduction_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (Y W : Matrix ι ι ℚ) (hY : IntegralMatrix p Y)
    (hW : IntegralMatrix p W) (hd : Y.det ≠ 0) (hv : padicValRat p Y.det = 0)
    (hred : ∀ i j, (W i j : ZMod p) = (Y i j : ZMod p)) :
    W.det ≠ 0 ∧ padicValRat p W.det = 0 := by
  let S := sixGateIntegralRing p
  let Y' : Matrix ι ι S := fun i j => ⟨Y i j, hY i j⟩
  let W' : Matrix ι ι S := fun i j => ⟨W i j, hW i j⟩
  have hY' : S.subtype.mapMatrix Y' = Y := rfl
  have hW' : S.subtype.mapMatrix W' = W := rfl
  have hred' : (sixGateReduction p).mapMatrix W' = (sixGateReduction p).mapMatrix Y' :=
    Matrix.ext hred
  have hu : sixGateReduction p Y'.det ≠ 0 := by
    apply (sixGateReduction_ne_zero_iff _ _).mpr
    change S.subtype Y'.det ≠ 0 ∧ padicValRat p (S.subtype Y'.det) = 0
    rw [RingHom.map_det,hY']
    exact ⟨hd,hv⟩
  have he : sixGateReduction p W'.det ≠ 0 := by
    rw [RingHom.map_det,hred',← RingHom.map_det]
    exact hu
  have h := (sixGateReduction_ne_zero_iff _ _).mp he
  change S.subtype W'.det ≠ 0 ∧ padicValRat p (S.subtype W'.det) = 0 at h
  rwa [RingHom.map_det,hW'] at h

theorem scaledAdjugate_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (Y : Matrix ι ι ℚ)
    (hY : IntegralMatrix p Y) (hd : Y.det ≠ 0) (hunit : padicValRat p Y.det = 0) :
    IntegralMatrix p (Y.det⁻¹ • Y.adjugate) := by
  let S := sixGateIntegralRing p
  let Y' : Matrix ι ι S := fun i j => ⟨Y i j, hY i j⟩
  have hmap : S.subtype.mapMatrix Y' = Y := rfl
  have hadd : S.subtype.mapMatrix Y'.adjugate = Y.adjugate := by
    rw [← hmap]
    exact RingHom.map_adjugate _ _
  intro i j
  have hentry := congrFun (congrFun hadd i) j
  change (Y'.adjugate i j : ℚ) = Y.adjugate i j at hentry
  rw [Matrix.smul_apply, smul_eq_mul, ← hentry]
  exact S.mul_mem (sixGateIntegralRing_inv_of_unit _ _ hd hunit) (Y'.adjugate i j).property

theorem det_one_add_prime_smul_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (E : Matrix ι ι ℚ) (hE : IntegralMatrix p E) :
    (1 + (p : ℚ) • E).det ≠ 0 := by
  let S := sixGateIntegralRing p
  let E' : Matrix ι ι S := fun i j => ⟨E i j, hE i j⟩
  let T : Matrix ι ι S := 1 + (p : S) • E'
  have hred : (sixGateReduction p).mapMatrix T = 1 := by
    ext i j
    change sixGateReduction p (T i j) = _
    simp only [T,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,map_natCast,
      ZMod.natCast_self,zero_mul,add_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  have hu : sixGateReduction p T.det ≠ 0 := by
    rw [RingHom.map_det,hred,Matrix.det_one]
    exact one_ne_zero
  have hsub : S.subtype.mapMatrix T = 1 + (p : ℚ) • E := by
    ext i j
    change S.subtype (T i j) = _
    simp only [T,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,map_natCast]
    have hterm : S.subtype (E' i j) = E i j := rfl
    rw [hterm]
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  have hn := (sixGateReduction_ne_zero_iff _ _).mp hu
  change S.subtype T.det ≠ 0 ∧ _ at hn
  rw [RingHom.map_det,hsub] at hn
  exact hn.1

/-- The local packets give the scaled right inverse of the block diagonal
form. In the dual Hermite basis the error left after multiplying by that
scaled inverse is a matrix multiple of p over the local ring. -/
theorem det_ne_zero_of_window_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (H Y D T B : Matrix ι ι ℚ)
    (hY : IntegralMatrix p Y) (hdet : Y.det ≠ 0) (hunit : padicValRat p Y.det = 0)
    (hT : IntegralMatrix p T) (hB : IntegralMatrix p B)
    (hDT : D*T = (p : ℚ)^5 • (1 : Matrix ι ι ℚ))
    (hH : H = Y*D*Y.transpose + (p : ℚ)^6 • B) :
    H.det ≠ 0 := by
  let L : Matrix ι ι ℚ := Y.det⁻¹ • Y.adjugate
  have hLY : L*Y = 1 := by
    change (Y.det⁻¹ • Y.adjugate)*Y = 1
    rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,inv_mul_cancel₀ hdet,one_smul]
  have hYT : Y.transpose * L.transpose = 1 := by
    rw [← Matrix.transpose_mul,hLY,Matrix.transpose_one]
  have hL : IntegralMatrix p L := scaledAdjugate_integral p Y hY hdet hunit
  let E := L*B*L.transpose*T
  have hE : IntegralMatrix p E := ((hL.multiply hB).multiply hL.transpose).multiply hT
  have heq : L*H*L.transpose*T = (p : ℚ)^5 • (1 + (p : ℚ) • E) := by
    have hmain : L*(Y*D*Y.transpose)*L.transpose*T = (p : ℚ)^5 • 1 := by
      calc
        _ = (L*Y)*D*(Y.transpose*L.transpose)*T := by noncomm_ring
        _ = _ := by rw [hLY,hYT,one_mul,mul_one,hDT]
    have hpert : L*((p : ℚ)^6 • B)*L.transpose*T = (p : ℚ)^6 • E := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    rw [hH,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,hmain,hpert,smul_add,smul_smul]
    rw [← pow_succ]
  have hpn : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  intro hz
  have h := congrArg Matrix.det heq
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,hz,mul_zero,zero_mul,zero_mul,
      Matrix.det_smul] at h
  exact (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hpn))
    (det_one_add_prime_smul_ne_zero p E hE)) h.symm

end OddZetaFour.G46.Padic


