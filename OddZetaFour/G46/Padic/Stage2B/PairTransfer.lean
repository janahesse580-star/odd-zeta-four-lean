import OddZetaFour.G46.Padic.Stage2B.ConcretePair

/-! Finite Laurent transfer for polynomial multipliers of a collision pair. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem localQuotient_X_pow_mul (A D : ℚ[X]) (s j : ℕ) (hD : D.coeff 0 ≠ 0) :
    localQuotient (X^s*A) D j = if s ≤ j then localQuotient A D (j-s) else 0 := by
  let T := truncSeries (j+1) (localQuotient A D)
  have hQ : X^(j+1) ∣ A-D*T := truncSeries_localQuotient_congruence A D hD (j+1)
  have ht : X^(j+1) ∣ X^s*A-D*(X^s*T) := by
    have he : X^s*A-D*(X^s*T) = X^s*(A-D*T) := by ring
    rw [he]
    exact dvd_mul_of_dvd_right hQ _
  rw [localQuotient_eq_coeff_of_congruence _ _ _ hD (j+1) ht j (by omega), coeff_X_pow_mul']
  simp only [T,truncSeries_coeff,ite_eq_left (show j-s<j+1 by omega)]

theorem pairLaurentCoeff_shifted_root_power (A D : ℚ[X]) (a b : ℚ) (ra rb s : ℕ)
    (i : Fin ra) (hd : (taylor a (D*(X-C b)^rb)).coeff 0 ≠ 0) :
    pairLaurentCoeff ((X-C a)^s*A) D a b ra rb i =
      if s ≤ ra-1-i.val then
        localQuotient (taylor a A) (taylor a (D*(X-C b)^rb)) (ra-1-i.val-s) else 0 := by
  simp only [pairLaurentCoeff,taylor_mul,taylor_pow,taylor_at_sub_linear]
  simpa only [taylor_mul,taylor_pow] using localQuotient_X_pow_mul (taylor a A)
    (taylor a (D*(X-C b)^rb)) s (ra-1-i.val) hd

private theorem poleOrder_positive (n k : ℕ) (hk : k ∈ kernelPoleSet n) : 0 < poleOrder n k := by
  rw [← kernelPoleOrder_eq_poleOrder]
  exact kernel_pole_order_positive n k hk

theorem collision_paired_weighted_residues_integral (n k l : ℕ) [Fact (windowPrime n).Prime]
    (hne : k ≠ l) (hk : k ∈ kernelPoleSet n) (hl : l ∈ kernelPoleSet n)
    (hDa : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-k)
    (hDb : ∀ t ∈ ((kernelPoleSet n).erase l).erase k, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-l)
    (A T : ℚ[X]) (hA : PolyInSubring (sixGateIntegralRing (windowPrime n)) A)
    (hT : PolyInSubring (sixGateIntegralRing (windowPrime n)) T) :
    let ra := poleOrder n k
    let rb := poleOrder n l
    let ha : 0 < ra := poleOrder_positive n k hk
    let hb : 0 < rb := poleOrder_positive n l hl
    let a := -(k : ℚ)
    let b := -(l : ℚ)
    let D := pairFarFactor n k l
    pairLaurentCoeff (T*A) D a b ra rb ⟨0,ha⟩ +
      pairLaurentCoeff (T*A) D b a rb ra ⟨0,hb⟩ ∈ sixGateIntegralRing (windowPrime n) := by
  dsimp only
  have h := collision_proper_pair_numerator_integral n k l hne hDa hDb (T*A)
    (polyInSubring_mul hT hA) (poleOrder n k+poleOrder n l-1)
  rwa [pairLaurentNumerator,coeff_add,clearedPrincipalSide_top _ _ _ _
    (poleOrder_positive n k hk),
    show poleOrder n k+poleOrder n l-1 = poleOrder n l+poleOrder n k-1 by omega,
    clearedPrincipalSide_top _ _ _ _
      (poleOrder_positive n l hl)] at h

def pairResidueAt (A D : ℚ[X]) (a b : ℚ) (ra rb : ℕ) : ℚ :=
  localQuotient (taylor a A) (taylor a (D*(X-C b)^rb)) (ra-1)

def pairSlot (A D : ℚ[X]) (a b : ℚ) (ra rb ell : ℕ) : ℚ :=
  if ell ≤ ra then localQuotient (taylor a A) (taylor a (D*(X-C b)^rb)) (ra-ell) else 0

theorem pairResidueAt_sub (A B D : ℚ[X]) (a b : ℚ) (ra rb : ℕ) :
    pairResidueAt (A-B) D a b ra rb = pairResidueAt A D a b ra rb - pairResidueAt B D a b ra rb := by
  have h := localQuotient_add (taylor a (A-B)) (taylor a B) (taylor a (D*(X-C b)^rb)) (ra-1)
  rw [← map_add,sub_add_cancel] at h
  unfold pairResidueAt
  linarith only [h]

theorem pairResidueAt_root_power (A D : ℚ[X]) (a b : ℚ) (ra rb ell : ℕ)
    (hra : 0 < ra) (hell : 0 < ell) (hD : (taylor a (D*(X-C b)^rb)).coeff 0 ≠ 0) :
    pairResidueAt ((X-C a)^(ell-1)*A) D a b ra rb = pairSlot A D a b ra rb ell := by
  have h := pairLaurentCoeff_shifted_root_power A D a b ra rb (ell-1) ⟨0,hra⟩ hD
  simp only [pairLaurentCoeff,Nat.sub_zero] at h
  have he : (ell-1 ≤ ra-1) = (ell ≤ ra) := propext (by omega)
  simpa only [pairResidueAt,pairSlot,he,show ra-1-(ell-1)=ra-ell by omega] using h

/-- In the normalized kernel, the sum of the two ℓ-th slots is a single
residue with polynomial weight, up to a locally integral scalar. -/
theorem collision_zeta_transfer (n k l ell : ℕ) [Fact (windowPrime n).Prime]
    (hk : k ∈ kernelPoleSet n) (hl : l ∈ kernelPoleSet n) (hne : k ≠ l) (hell : 0 < ell)
    (hsepa : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-k)
    (hsepb : ∀ t ∈ ((kernelPoleSet n).erase l).erase k, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-l)
    (A : ℚ[X]) (hA : PolyInSubring (sixGateIntegralRing (windowPrime n)) A) :
    let a := -(k : ℚ)
    let b := -(l : ℚ)
    let ra := poleOrder n k
    let rb := poleOrder n l
    let D := pairFarFactor n k l
    ∃ z : ℚ, z ∈ sixGateIntegralRing (windowPrime n) ∧
      pairSlot A D a b ra rb ell + pairSlot A D b a rb ra ell =
        pairResidueAt (((X-C a)^(ell-1)-(X-C b)^(ell-1))*A) D a b ra rb + z := by
  let a := -(k : ℚ)
  let b := -(l : ℚ)
  let ra := poleOrder n k
  let rb := poleOrder n l
  let D := pairFarFactor n k l
  let Qa : ℚ[X] := (X-C a)^(ell-1)
  let Qb : ℚ[X] := (X-C b)^(ell-1)
  let S := sixGateIntegralRing (windowPrime n)
  have hpole (t : ℕ) (ht : t ∈ kernelPoleSet n) : 0 < poleOrder n t := by
    rw [← kernelPoleOrder_eq_poleOrder]
    exact kernel_pole_order_positive n t ht
  have hab : a ≠ b := by
    intro h
    exact hne (by exact_mod_cast (neg_injective h))
  have hDa : (taylor a (D*(X-C b)^rb)).coeff 0 ≠ 0 := by
    rw [taylor_coeff_zero,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    exact mul_ne_zero (pair_far_eval_ne_zero n k l) (pow_ne_zero _ (sub_ne_zero.mpr hab))
  have hDb : (taylor b (D*(X-C a)^ra)).coeff 0 ≠ 0 := by
    rw [taylor_coeff_zero,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    apply mul_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr hab.symm))
    dsimp only [D,b]
    rw [pairFarFactor_comm n k l]
    exact pair_far_eval_ne_zero n l k
  have hQb : PolyInSubring S Qb := polyInSubring_pow
    (polyInSubring_sub polyInSubring_X (polyInSubring_C (S.neg_mem (natCast_mem S l)))) _
  have hReg : pairResidueAt (Qb*A) D a b ra rb + pairResidueAt (Qb*A) D b a rb ra ∈ S := by
    simpa only [pairResidueAt,pairLaurentCoeff,Nat.sub_zero] using
      collision_paired_weighted_residues_integral n k l hne hk hl hsepa hsepb A Qb hA hQb
  refine ⟨_, hReg,?_⟩
  change pairSlot A D a b ra rb ell + pairSlot A D b a rb ra ell =
    pairResidueAt ((Qa-Qb)*A) D a b ra rb +
      (pairResidueAt (Qb*A) D a b ra rb + pairResidueAt (Qb*A) D b a rb ra)
  have ha' : pairResidueAt (Qa*A) D a b ra rb = pairSlot A D a b ra rb ell :=
    pairResidueAt_root_power A D a b ra rb ell (hpole k hk) hell hDa
  have hb' : pairResidueAt (Qb*A) D b a rb ra = pairSlot A D b a rb ra ell :=
    pairResidueAt_root_power A D b a rb ra ell (hpole l hl) hell hDb
  rw [sub_mul,pairResidueAt_sub,ha',hb']
  ring

/-- Substitution at the near root exhibits the exact `p^(ell+4)` that
appears when the polynomial ζ weight is placed beside the singular fifth
inverse powers. -/
theorem collision_zeta_polynomial_scaled (p a : ℚ) (ell : ℕ) (hell : 0 < ell) :
    C (p^5) * (X^5 * ((((X-C a)^(ell-1) - (X-C (a+p))^(ell-1)).comp
      (C p*X+C a)))) = C (p^(ell+4)) * (X^5*(X^(ell-1)-(X-1)^(ell-1))) := by
  simp only [sub_comp,pow_comp,X_comp,C_comp]
  have h₁ : C p*X+C a-C a = C p*X := by ring
  have h₂ : C p*X+C a-C (a+p) = C p*(X-1) := by rw [C_add]; ring
  rw [h₁,h₂,mul_pow,mul_pow,← mul_sub,mul_left_comm (X^5),← mul_assoc,
    ← C_pow,← C_mul,← pow_add,show 5+(ell-1)=ell+4 by omega]

theorem pairSlot_C_mul (A D : ℚ[X]) (a b : ℚ) (ra rb ell : ℕ) (x : ℚ) :
    pairSlot (C x*A) D a b ra rb ell = x*pairSlot A D a b ra rb ell := by
  simp only [pairSlot,taylor_mul,taylor_C,localQuotient_C_mul]
  split_ifs <;> simp

theorem frozen_slot_scaled (n k l ell : ℕ) [hp : Fact (windowPrime n).Prime]
    (hk : k ∈ kernelPoleSet n) (hl : l ∈ kernelPoleSet n) (hne : k ≠ l) (_hell : 0 < ell)
    (f g : ℚ[X]) :
    (if ell ≤ poleOrder n k then localPrincipal n k ell f g else 0) =
      (windowPrime n : ℚ)^6 * pairSlot
        (pairTestNumerator n (normalization n/(windowPrime n : ℚ)^6) f g)
        (pairFarFactor n k l) (-(k : ℚ)) (-(l : ℚ)) (poleOrder n k) (poleOrder n l) ell := by
  let p := windowPrime n
  let A := pairTestNumerator n (normalization n/(p : ℚ)^6) f g
  let D := pairFarFactor n k l
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hN : normalization n = (p : ℚ)^6*(normalization n/(p : ℚ)^6) := by field_simp
  have hAx : pairTestNumerator n (normalization n) f g = C ((p : ℚ)^6)*A := by
    rw [hN,pairTestNumerator,C_mul]
    simp only [A,pairTestNumerator,mul_assoc]
  rw [←pairSlot_C_mul,←hAx]
  unfold localPrincipal pairSlot pairTestNumerator
  rw [regularDenominator_pairFarFactor n k l hk hl hne]
  simp only [pairPoleFactor,C_neg,sub_neg_eq_add]

theorem frozen_collision_zeta_transfer (n k l ell : ℕ) [Fact (windowPrime n).Prime]
    (hk : k ∈ kernelPoleSet n) (hl : l ∈ kernelPoleSet n) (hne : k ≠ l) (hell : 0 < ell)
    (ha : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-k)
    (hb : ∀ t ∈ ((kernelPoleSet n).erase l).erase k, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-l)
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    let a := -(k : ℚ)
    let b := -(l : ℚ)
    let A := pairTestNumerator n (normalization n/(windowPrime n : ℚ)^6) f g
    ∃ z : ℚ, z ∈ sixGateIntegralRing (windowPrime n) ∧
      (if ell ≤ poleOrder n k then localPrincipal n k ell f g else 0) +
        (if ell ≤ poleOrder n l then localPrincipal n l ell f g else 0) =
      (windowPrime n : ℚ)^6 *
        (pairResidueAt (((X-C a)^(ell-1)-(X-C b)^(ell-1))*A) (pairFarFactor n k l)
          a b (poleOrder n k) (poleOrder n l) + z) := by
  let A := pairTestNumerator n (normalization n/(windowPrime n : ℚ)^6) f g
  have hA := pairTestNumerator_integral n _ _ f g (normalization_div_window_prime_pow_six_mem n) hf hg
  obtain ⟨z,hz,he⟩ := collision_zeta_transfer n k l ell hk hl hne hell ha hb A hA
  refine ⟨z,hz,?_⟩
  rw [frozen_slot_scaled n k l ell hk hl hne hell f g,
    frozen_slot_scaled n l k ell hl hk hne.symm hell f g,pairFarFactor_comm n l k,←mul_add]
  exact congrArg ((windowPrime n : ℚ)^6 * ·) he

end OddZetaFour.G46.Padic
