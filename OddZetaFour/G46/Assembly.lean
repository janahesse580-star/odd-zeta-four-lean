import OddZetaFour.G46.PolynomialModel
import OddZetaSix.SixAssembly
import OddZetaSix.SixGateLocal
import Mathlib.NumberTheory.PrimesCongruentOne

noncomputable section

namespace OddZetaFour.G46

open Filter OddZetaSix
open scoped Topology

/-- The two remaining algebraic interfaces and the two rate interfaces for the
actual G46 kernel. Providing this structure is a separate theorem. -/
structure ProofInputs (A C : ℝ) where
  primitive : ℕ → MvPolynomial (Fin 4) ℤ
  content : ℕ → ℚ
  content_nonzero : ∀ n, content n ≠ 0
  degree_bound : ∀ n, (primitive n).totalDegree ≤ fourRank n
  determinant_identity : ∀ n,
    (content n : ℝ) * (primitive n).eval₂ (Int.castRingHom ℝ) fourValues =
      (fourFunctional n).det
  gate : ∀ Q : ℤ, 0 < Q → ∀ N : ℕ, ∃ n ≥ N,
    ∀ q : Fin 4 → ℚ, (∀ k, ∃ z : ℤ, (Q : ℚ)*q k = (z : ℚ)) →
      (primitive n).eval₂ (Int.castRingHom ℚ) q ≠ 0
  analytic : ∀ᶠ n : ℕ in atTop,
    |(fourFunctional n).det| ≤ Real.exp (A * normalizer n)
  arithmetic : ∀ᶠ n : ℕ in atTop,
    |(content n : ℝ)|⁻¹ ≤ Real.exp (C * normalizer n)

private theorem eval_rat_real (P : MvPolynomial (Fin 4) ℤ) (q : Fin 4 → ℚ) :
    ((P.eval₂ (Int.castRingHom ℚ) q : ℚ) : ℝ) =
      P.eval₂ (Int.castRingHom ℝ) (fun k => (q k : ℝ)) := by
  have h := MvPolynomial.hom_eval₂ P (Int.castRingHom ℚ) (Rat.castHom ℝ) q
  have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
    RingHom.ext fun z => by simp
  simpa only [hcomp, Rat.coe_castHom] using h

theorem primitive_exp_bound {A C : ℝ} (data : ProofInputs A C) : ∀ᶠ n : ℕ in atTop,
    |(data.primitive n).eval₂ (Int.castRingHom ℝ) fourValues| ≤
      Real.exp ((A + C) * normalizer n) := by
  filter_upwards [data.analytic,data.arithmetic] with n ha hc
  have hγ : (data.content n : ℝ) ≠ 0 := by exact_mod_cast data.content_nonzero n
  have he : (data.primitive n).eval₂ (Int.castRingHom ℝ) fourValues =
      (data.content n : ℝ)⁻¹ * (fourFunctional n).det := by
    rw [← data.determinant_identity n, inv_mul_cancel_left₀ hγ]
  rw [he,abs_mul,abs_inv]
  refine (mul_le_mul hc ha (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

/-- Conditional assembly for the concrete four zeta weights. This declaration
does not itself supply the arithmetic or analytic estimates or the prime gate. -/
theorem exists_irrational_riemannZeta_seven_to_thirteen_of_budget_inputs
    {A C : ℝ} (hnet : A + C < 0) (data : ProofInputs A C) : FourZetaIrrational := by
  by_contra hall
  have hrat : ∀ i : Fin 4, ∃ q : ℚ, (q : ℝ) = fourValues i := by
    intro i
    have hni : ¬ Irrational (fourValues i) := by
      intro hi
      exact hall ⟨7+2*i.val, fourWeights_index i, hi⟩
    unfold Irrational at hni
    push Not at hni
    exact hni
  choose q hq using hrat
  obtain ⟨Q,hQ,hInt⟩ := OddZetaSix.common_denominator_exists q
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.mp (primitive_exp_bound data)
  let δ : ℝ := -(A + C)
  have hδ : 0 < δ := neg_pos.mpr hnet
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨N₂,hN₂⟩ := exists_nat_gt (70*Real.log (Q : ℝ)/(3220*δ))
  let N := max (max N₁ N₂) 1
  obtain ⟨n,hn,hne⟩ := data.gate Q hQ N
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hnPos : 0 < n := (le_max_right (max N₁ N₂) 1).trans hn
  have hl := OddZetaSix.one_le_abs_cleared_evaluation (data.primitive n) q Q (fourRank n)
    hQ.ne' (data.degree_bound n) hInt (hne q hInt)
  have hlR : (1 : ℝ) ≤ (Q : ℝ)^(fourRank n) *
      |(data.primitive n).eval₂ (Int.castRingHom ℝ) fourValues| := by
    have hcast : (1 : ℝ) ≤
        ((|(Q : ℚ)^fourRank n * (data.primitive n).eval₂ (Int.castRingHom ℚ) q| : ℚ) : ℝ) := by
      exact_mod_cast hl
    rw [Rat.cast_abs, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, eval_rat_real,
      abs_mul, abs_pow, abs_of_pos hQR, funext hq] at hcast
    exact hcast
  have hcomb := hlR.trans (mul_le_mul_of_nonneg_left (hN₁ n hn1) (pow_nonneg hQR.le _))
  have hQpow : (Q : ℝ)^fourRank n = Real.exp ((fourRank n : ℝ)*Real.log (Q : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hQR, mul_comm]
  rw [hQpow,← Real.exp_add] at hcomb
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnPos
  have hN : 70*Real.log (Q : ℝ)/(3220*δ) < (n : ℝ) :=
    hN₂.trans_le (by exact_mod_cast hn2)
  have hm := (div_lt_iff₀ (show 0<3220*δ by positivity)).mp hN
  have hmn := mul_lt_mul_of_pos_right hm hnR
  have hneg : (fourRank n : ℝ)*Real.log (Q : ℝ) +
      (A + C) * normalizer n < 0 := by
    unfold fourRank normalizer
    push_cast
    dsimp [δ] at hmn
    nlinarith only [hmn]
  exact (not_lt_of_ge hcomb) (Real.exp_lt_one_iff.mpr hneg)


/-- Assembly with the concrete G46 polynomial normalization and the rounded
Stage 1B rate budgets. The fourth-derivative identity, prime gate and the two rate
estimates are the mathematical inputs to this implication. -/
theorem exists_irrational_riemannZeta_seven_to_thirteen_of_rates
    (identity : ∀ n, MvPolynomial.eval₂ (algebraMap ℚ ℝ) fourValues (Hpoly n).det =
      (fourFunctional n).det)
    (gate : ∀ Q : ℤ, 0 < Q → ∀ N : ℕ, ∃ n ≥ N,
      ∀ q : Fin 4 → ℚ, (∀ k, ∃ z : ℤ, (Q : ℚ) * q k = (z : ℚ)) →
        (primitive n).eval₂ (Int.castRingHom ℚ) q ≠ 0)
    (analytic : ∀ᶠ n : ℕ in atTop,
      |(fourFunctional n).det| ≤ Real.exp ((-6110 / 1000 : ℝ) * normalizer n))
    (arithmetic : ∀ᶠ n : ℕ in atTop,
      |(content n : ℝ)|⁻¹ ≤ Real.exp ((6050 / 1000 : ℝ) * normalizer n)) :
    FourZetaIrrational :=
  exists_irrational_riemannZeta_seven_to_thirteen_of_budget_inputs (by norm_num)
    ⟨primitive, content, content_ne_zero, primitive_degree,
      fun n => (primitive_eval_formal n).trans (identity n), gate, analytic, arithmetic⟩


/-- The auxiliary prime at rank parameter n. -/
def primeIndex (n : ℕ) : ℕ := 39 * n + 1

/-- The local nonvanishing input on p-integral rational specializations. -/
def PointwisePrimeGate : Prop :=
  ∀ (n : ℕ) [Fact (primeIndex n).Prime] (q : Fin 4 → ℚ),
    (∀ i, q i ∈ sixGateIntegralRing (primeIndex n)) →
      ((Hpoly n).map (MvPolynomial.eval q)).det ≠ 0

/-- The prescribed prime progression has a term past every n-threshold that
also avoids any positive denominator Q. -/
theorem prime_above (Q N : ℕ) (hQ : 0 < Q) :
    ∃ n ≥ N, (primeIndex n).Prime ∧ ¬ primeIndex n ∣ Q := by
  obtain ⟨p, hp, hgt, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one (max (39 * N + 1) Q) (by decide : 39 ≠ 0)
  have hN : 39 * N + 1 < p := lt_of_le_of_lt (le_max_left _ _) hgt
  have hQp : Q < p := lt_of_le_of_lt (le_max_right _ _) hgt
  have hrem : p % 39 = 1 := by simpa [Nat.ModEq] using hmod
  have heq : primeIndex (p / 39) = p := by
    unfold primeIndex
    simpa [hrem] using Nat.div_add_mod p 39
  refine ⟨p / 39, by omega, by simpa only [heq] using hp, ?_⟩
  rw [heq]
  intro hdvd
  exact (not_le_of_gt hQp) (Nat.le_of_dvd hQ hdvd)

/-- Apply the pointwise gate on the prime subsequence after clearing the
rational coordinates by a common denominator. -/
theorem subsequence_of_local_nonzero (hlocal : PointwisePrimeGate) :
    ∀ Q : ℤ, 0 < Q → ∀ N : ℕ, ∃ n ≥ N,
      ∀ q : Fin 4 → ℚ, (∀ k, ∃ z : ℤ, (Q : ℚ) * q k = (z : ℚ)) →
        (primitive n).eval₂ (Int.castRingHom ℚ) q ≠ 0 := by
  intro Q hQ N
  obtain ⟨n, hn, hp, hnd⟩ := prime_above Q.natAbs N (Int.natAbs_pos.mpr hQ.ne')
  let : Fact (primeIndex n).Prime := ⟨hp⟩
  refine ⟨n, hn, ?_⟩
  intro q hq
  have hQne : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hint (i : Fin 4) : q i ∈ sixGateIntegralRing (primeIndex n) := by
    obtain ⟨a, ha⟩ := hq i
    have heq : q i = (a : ℚ) * (Q : ℚ)⁻¹ := by
      apply mul_left_cancel₀ hQne
      rw [ha]
      field_simp
    have hQval : padicValRat (primeIndex n) (Q : ℚ) = 0 := by
      have hndZ : ¬ ((primeIndex n : ℤ) ∣ Q) :=
        fun hd => hnd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
      rw [padicValRat.of_int]
      exact_mod_cast padicValInt.eq_zero_of_not_dvd hndZ
    rw [heq]
    exact (sixGateIntegralRing (primeIndex n)).mul_mem (intCast_mem _ a)
      (sixGateIntegralRing_inv_of_unit _ _ hQne hQval)
  have hdet := hlocal n q hint
  intro h0
  apply hdet
  change ((MvPolynomial.eval q).mapMatrix (Hpoly n)).det = _
  rw [← RingHom.map_det, primitive_det_eq n, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_map, h0, mul_zero]

/-- Structural assembly for G46 with the rounded rate budgets −6.110 and
6.050. The fourth-derivative identity and pointwise prime gate are explicit
hypotheses, as are the two asymptotic rates. -/
theorem exists_irrational_riemannZeta_seven_to_thirteen_of_inputs
    (identity : ∀ n, MvPolynomial.eval₂ (algebraMap ℚ ℝ) fourValues (Hpoly n).det =
      (fourFunctional n).det)
    (gate : PointwisePrimeGate)
    (analytic : ∀ᶠ n : ℕ in atTop,
      |(fourFunctional n).det| ≤ Real.exp ((-6110 / 1000 : ℝ) * normalizer n))
    (arithmetic : ∀ᶠ n : ℕ in atTop,
      |(content n : ℝ)|⁻¹ ≤ Real.exp ((6050 / 1000 : ℝ) * normalizer n)) :
    ∃ s ∈ ({7, 9, 11, 13} : Finset ℕ), Irrational ((riemannZeta (s : ℂ)).re) :=
  exists_irrational_riemannZeta_seven_to_thirteen_of_budget_inputs (by norm_num)
    ⟨primitive, content, content_ne_zero, primitive_degree,
      fun n => (primitive_eval_formal n).trans (identity n),
      subsequence_of_local_nonzero gate, analytic, arithmetic⟩

end OddZetaFour.G46


