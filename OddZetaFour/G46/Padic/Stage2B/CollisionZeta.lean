import OddZetaFour.G46.Padic.Stage2B.SignedHarmonics
import OddZetaFour.G46.Padic.Stage2B.PairTransfer

/-! The four affine coordinates of the folded collision moment. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Padic

theorem pairedZetaMoment_sum_slots (n k : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X]) :
    pairedZetaMoment n q f g k = ∑ j : Fin 4,
      let ℓ := 3+2*j.val
      (2*((ℓ+3).choose 4 : ℚ)*q j) *
        (if ℓ ≤ poleOrder n k then localPrincipal n k ℓ f g else 0) := by
  unfold pairedZetaMoment
  have he (ℓ : ℕ) : MvPolynomial.eval q (zetaSymbol ℓ) =
      ∑ j : Fin 4, if ℓ = 3+2*j.val then q j else 0 := by
    simp [zetaSymbol,apply_ite]
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let m := 3+2*i.val
  have hsign : reflectedSign m = 1 := by
    have he : Even (m+1) := ⟨i.val+2, by dsimp [m]; omega⟩
    exact he.neg_one_pow
  change (∑ ℓ ∈ Icc 1 (poleOrder n k),
      ((ℓ+3).choose 4 : ℚ)*localPrincipal n k ℓ f g *
        ((1+reflectedSign ℓ)*(if ℓ=m then q i else 0))) =
    (2*((m+3).choose 4 : ℚ)*q i) * (if m ≤ poleOrder n k then localPrincipal n k m f g else 0)
  by_cases hm : m ≤ poleOrder n k
  · rw [Finset.sum_eq_single_of_mem m (mem_Icc.mpr ⟨by dsimp [m]; omega,hm⟩)]
    · simp only [if_true,hsign,ite_eq_left hm]
      ring
    · intro ℓ _ hne
      simp [hne]
  · rw [Finset.sum_eq_zero]
    · simp [hm]
    · intro ℓ hℓ
      have hne : ℓ ≠ m := fun e => hm (e ▸ (mem_Icc.mp hℓ).2)
      simp [hne]

theorem actual_collision_zeta_sum (n k l : ℕ) [Fact (windowPrime n).Prime]
    (hk : k ∈ kernelPoleSet n) (hl : l ∈ kernelPoleSet n) (hne : k ≠ l)
    (ha : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-k)
    (hb : ∀ t ∈ ((kernelPoleSet n).erase l).erase k, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-l)
    (q : Fin 4 → ℚ) (hq : ∀ j, q j ∈ sixGateIntegralRing (windowPrime n))
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    let a := -(k : ℚ)
    let b := -(l : ℚ)
    let A := pairTestNumerator n (normalization n/(windowPrime n : ℚ)^6) f g
    ∃ z : ℚ, z ∈ sixGateIntegralRing (windowPrime n) ∧
      pairedZetaMoment n q f g k + pairedZetaMoment n q f g l =
        (windowPrime n : ℚ)^6 * ((∑ j : Fin 4,
          let m := 3+2*j.val
          (2*((m+3).choose 4 : ℚ)*q j) *
            pairResidueAt (((X-C a)^(m-1)-(X-C b)^(m-1))*A) (pairFarFactor n k l)
              a b (poleOrder n k) (poleOrder n l)) + z) := by
  classical
  let p := windowPrime n
  let c : Fin 4 → ℚ := fun j => 2*((3+2*j.val+3).choose 4 : ℚ)*q j
  have he (j : Fin 4) := frozen_collision_zeta_transfer n k l (3+2*j.val) hk hl hne
    (by omega) ha hb f g hf hg
  choose z hz heq using he
  refine ⟨∑ j, c j*z j, (sixGateIntegralRing p).sum_mem (fun j _ => ?_), ?_⟩
  · have h2 : (2 : ℚ) ∈ sixGateIntegralRing p := natCast_mem _ 2
    exact (sixGateIntegralRing p).mul_mem ((sixGateIntegralRing p).mul_mem
      ((sixGateIntegralRing p).mul_mem h2 (natCast_mem _ _)) (hq j)) (hz j)
  · rw [pairedZetaMoment_sum_slots,pairedZetaMoment_sum_slots,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [← mul_add, heq j]
    dsimp [c,p]
    ring

end OddZetaFour.G46.Padic
