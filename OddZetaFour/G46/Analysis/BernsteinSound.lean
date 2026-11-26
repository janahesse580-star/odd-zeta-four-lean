import OddZetaFour.G46.Certificate.Analytic.FastGeometry
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic
import Batteries.Tactic.OpenPrivate

/-! Exact Bernstein certificates for the four polynomial expressions used by
the clipped-circle Hessian checker. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic Finset
open private quarticRange12 derivativeAbs12 secondLower12 logNumerLower60
  from OddZetaFour.G46.Certificate.Analytic.FastGeometry

def quarticValue (g : Quartic) (t : ℝ) : ℝ :=
  (g.a:ℝ)+g.b*t+g.c*t^2+g.d*t^3+g.e*t^4

def quarticSlope (g : Quartic) (t : ℝ) : ℝ :=
  (g.b:ℝ)+2*g.c*t+3*g.d*t^2+4*g.e*t^3

def quarticSecond (g : Quartic) (t : ℝ) : ℝ :=
  (2:ℝ)*g.c+6*g.d*t+12*g.e*t^2

theorem quarticValue_deriv (g : Quartic) (t : ℝ) :
    HasDerivAt (quarticValue g) (quarticSlope g t) t := by
  have h := hasDerivAt_id t
  have h1 := HasDerivAt.add (hasDerivAt_const t (g.a:ℝ)) (h.const_mul (g.b:ℝ))
  have h2 := HasDerivAt.add h1 ((h.pow 2).const_mul (g.c:ℝ))
  have h3 := HasDerivAt.add h2 ((h.pow 3).const_mul (g.d:ℝ))
  have h4 := HasDerivAt.add h3 ((h.pow 4).const_mul (g.e:ℝ))
  unfold quarticValue
  simpa only [Pi.add_def,Pi.pow_apply,id_eq] using
    HasDerivAt.congr_deriv h4 (g' := quarticSlope g t) (by simp [quarticSlope] <;> ring)

theorem quarticSlope_deriv (g : Quartic) (t : ℝ) :
    HasDerivAt (quarticSlope g) (quarticSecond g t) t := by
  have h := hasDerivAt_id t
  have h1 := HasDerivAt.add (hasDerivAt_const t (g.b:ℝ)) (h.const_mul (2*(g.c:ℝ)))
  have h2 := HasDerivAt.add h1 ((h.pow 2).const_mul (3*(g.d:ℝ)))
  have h3 := HasDerivAt.add h2 ((h.pow 3).const_mul (4*(g.e:ℝ)))
  unfold quarticSlope
  simpa only [Pi.add_def,Pi.pow_apply,id_eq] using
    HasDerivAt.congr_deriv h3 (g' := quarticSecond g t) (by simp [quarticSecond] <;> ring)

private def basis (n : ℕ) (i : Fin (n+1)) (t : ℝ) : ℝ :=
  (n.choose i.val : ℝ)*t^i.val*(1-t)^(n-i.val)

private def bernsteinSum {n : ℕ} (c : Fin (n+1) → ℤ) (t : ℝ) : ℝ :=
  ∑ i, (c i : ℝ)*basis n i t

private theorem basis_sum (n : ℕ) (t : ℝ) : (∑ i, basis n i t) = 1 := by
  let f (i : ℕ) : ℝ := (n.choose i:ℝ)*t^i*(1-t)^(n-i)
  change (∑ i : Fin (n+1),f i.val) = 1
  rw [Fin.sum_univ_eq_sum_range]
  have h := add_pow t (1-t) n
  rw [show t+(1-t)=1 by ring,one_pow] at h
  rw [h]
  exact sum_congr rfl (fun i _=>by unfold f; ring)

private theorem bernstein_lower {n : ℕ} (coeff : Fin (n+1) → ℤ)
    {m : ℤ} (hcoeff : ∀ i, m≤coeff i) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    (m:ℝ) ≤ bernsteinSum coeff t := by
  have ht₀ : 0≤t := ht.1
  have ht₁ : 0≤1-t := sub_nonneg.mpr ht.2
  have H : (∑ i : Fin (n+1),(m:ℝ)*basis n i t) ≤ bernsteinSum coeff t := by
    exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcoeff i) (by unfold basis; positivity)
  rwa [←mul_sum,basis_sum,mul_one] at H

private theorem bernstein_upper {n : ℕ} (coeff : Fin (n+1) → ℤ)
    {m : ℤ} (hcoeff : ∀ i, coeff i≤m) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    bernsteinSum coeff t ≤ (m:ℝ) := by
  have ht₀ : 0≤t := ht.1
  have ht₁ : 0≤1-t := sub_nonneg.mpr ht.2
  have H : bernsteinSum coeff t ≤ (∑ i : Fin (n+1),(m:ℝ)*basis n i t) := by
    exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcoeff i) (by unfold basis; positivity)
  rwa [←mul_sum,basis_sum,mul_one] at H

private def quarticBernstein (g : Quartic) : Fin 5 → ℤ :=
  ![12*g.a, 12*g.a+3*g.b, 12*g.a+6*g.b+2*g.c, 12*g.a+9*g.b+6*g.c+3*g.d,
    12*g.a+12*(g.b+g.c+g.d+g.e)]

private def slopeBernstein (g : Quartic) : Fin 4 → ℤ :=
  ![12*g.b, 12*g.b+8*g.c, 12*g.b+16*g.c+12*g.d, 12*g.b+24*g.c+36*g.d+48*g.e]

private def secondBernstein (g : Quartic) : Fin 3 → ℤ :=
  ![24*g.c, 24*g.c+36*g.d, 24*g.c+72*g.d+144*g.e]

private def logNumerBernstein (g : Quartic) : Fin 7 → ℤ :=
  let a := 2*g.c*g.a-g.b*g.b
  let b := 6*g.d*g.a-2*g.b*g.c
  let c := 12*g.e*g.a-2*g.c*g.c
  let d := 4*g.b*g.e-4*g.c*g.d
  let e := -2*g.c*g.e-3*g.d*g.d
  let f := -6*g.d*g.e
  let h := -4*g.e*g.e
  ![60*a,60*a+10*b,60*a+20*b+4*c,60*a+30*b+12*c+3*d,
    60*a+40*b+24*c+12*d+4*e,60*a+50*b+40*c+30*d+20*e+10*f,
    60*a+60*(b+c+d+e+f+h)]

private theorem quarticBernstein_eq (g : Quartic) (t : ℝ) :
    bernsteinSum (quarticBernstein g) t = 12*quarticValue g t := by
  norm_num [bernsteinSum,basis,quarticBernstein,quarticValue,Fin.sum_univ_succ,Nat.choose]
  ring

private theorem slopeBernstein_eq (g : Quartic) (t : ℝ) :
    bernsteinSum (slopeBernstein g) t = 12*quarticSlope g t := by
  norm_num [bernsteinSum,basis,slopeBernstein,quarticSlope,Fin.sum_univ_succ,Nat.choose]
  ring

private theorem secondBernstein_eq (g : Quartic) (t : ℝ) :
    bernsteinSum (secondBernstein g) t = 12*quarticSecond g t := by
  norm_num [bernsteinSum,basis,secondBernstein,quarticSecond,Fin.sum_univ_succ,Nat.choose]
  ring

private theorem logNumerBernstein_eq (g : Quartic) (t : ℝ) :
    bernsteinSum (logNumerBernstein g) t =
      60*(quarticSecond g t*quarticValue g t-(quarticSlope g t)^2) := by
  norm_num [bernsteinSum,basis,logNumerBernstein,quarticValue,quarticSlope,quarticSecond,
    Fin.sum_univ_succ,Nat.choose]
  ring

theorem quartic_range12_sound (g : Quartic) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    ((quarticRange12 g).1:ℝ) ≤ 12*quarticValue g t ∧
      12*quarticValue g t ≤ ((quarticRange12 g).2:ℝ) := by
  rw [←quarticBernstein_eq]
  constructor
  · apply bernstein_lower _ _ ht
    intro i
    fin_cases i <;> simp [quarticRange12,quarticBernstein, min_le_iff]
  · apply bernstein_upper _ _ ht
    intro i
    fin_cases i <;> simp [quarticRange12,quarticBernstein, le_max_iff]

private theorem abs_cast_int_le_of_natAbs_le (x s : ℤ) (h : (x.natAbs:ℤ)≤s) :
    -s ≤ x ∧ x ≤ s := by
  have h' : |x| ≤ s := by exact Int.natCast_natAbs x ▸ h
  exact abs_le.mp h'

theorem quartic_slope12_sound (g : Quartic) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    |12*quarticSlope g t| ≤ (derivativeAbs12 g:ℝ) := by
  rw [←slopeBernstein_eq,abs_le,←Int.cast_neg]
  have H (i : Fin 4) : ((slopeBernstein g i).natAbs:ℤ) ≤ derivativeAbs12 g := by
    fin_cases i <;> simp [derivativeAbs12,slopeBernstein,le_max_iff]
  exact ⟨bernstein_lower _ (fun i => (abs_cast_int_le_of_natAbs_le _ _ (H i)).1) ht,
    bernstein_upper _ (fun i => (abs_cast_int_le_of_natAbs_le _ _ (H i)).2) ht⟩

theorem quartic_second12_sound (g : Quartic) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    (secondLower12 g:ℝ) ≤ 12*quarticSecond g t := by
  rw [←secondBernstein_eq]
  apply bernstein_lower _ _ ht
  intro i
  fin_cases i <;> simp [secondLower12,secondBernstein,min_le_iff]

theorem quartic_log_numer60_sound (g : Quartic) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    (logNumerLower60 g:ℝ) ≤ 60*(quarticSecond g t*quarticValue g t-(quarticSlope g t)^2) := by
  rw [←logNumerBernstein_eq]
  apply bernstein_lower _ _ ht
  intro i
  fin_cases i <;> simp [logNumerLower60,logNumerBernstein,min_le_iff] <;> omega

end OddZetaFour.G46.Analysis
