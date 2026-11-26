import OddZetaFour.G46.Padic.RegularPrincipal
import OddZetaFour.G46.Padic.ReflectedPrincipal

/-! The regular and singular parts of the isolated G46 pole contributions. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem lowerHarmonic_eq_harmonicCutoff (s m : ℕ) :
    lowerHarmonic s m = harmonicCutoff s m := by
  symm
  unfold lowerHarmonic harmonicCutoff
  refine sum_bij (fun a _ => a+1) ?_ ?_ ?_ ?_
  · intro a ha
    have := mem_range.mp ha
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ hab
    omega
  · intro b hb
    have := mem_Icc.mp hb
    exact ⟨b-1, mem_range.mpr (by omega), by omega⟩
  · intro a _
    push_cast
    rfl

/-- The evaluated contribution of one actual pole of the frozen matrix. -/
def isolatedPoleContribution (n k : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X]) : ℚ :=
  (MvPolynomial.eval q) (∑ ℓ ∈ Icc 1 (poleOrder n k), poleMomentTerm n f g k ℓ)

/-- The contribution of the summand indexed by the first multiple of the prime. -/
def isolatedSingularMoment (p n k : ℕ) (f g : ℚ[X]) : ℚ :=
  - ∑ ℓ ∈ Icc 1 (poleOrder n k),
    ((ℓ+3).choose 4 : ℚ) * localPrincipal n k ℓ f g * (1/(p : ℚ)^(ℓ+4))

theorem eval_zetaSymbol_mem (p : ℕ) [Fact p.Prime]
    (q : Fin 4 → ℚ) (hq : ∀ a, q a ∈ sixGateIntegralRing p) (ℓ : ℕ) :
    (MvPolynomial.eval q) (zetaSymbol ℓ) ∈ sixGateIntegralRing p := by
  unfold zetaSymbol
  rw [map_sum]
  apply (sixGateIntegralRing p).sum_mem
  intro a _
  split_ifs with h
  · simpa using hq a
  · simpa using (sixGateIntegralRing p).zero_mem

/-- Every frozen contribution from one separated pole splits into its sole
possible singular harmonic term and a p^6-integral remainder. -/
theorem isolated_pole_contribution_split (n k : ℕ) [hp : Fact (windowPrime n).Prime]
    (q : Fin 4 → ℚ) (hq : ∀ a, q a ∈ sixGateIntegralRing (windowPrime n))
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g)
    (hk : k ∈ kernelPoleSet n)
    (hsep : ∀ a ∈ (kernelPoleSet n).erase k, ¬ (windowPrime n : ℤ) ∣ (a : ℤ)-k)
    (hcut : k-10*n-1 < 2*windowPrime n) :
    ∃ e : ℚ, e ∈ sixGateIntegralRing (windowPrime n) ∧
      isolatedPoleContribution n k q f g =
        (if windowPrime n ≤ k-10*n-1 then isolatedSingularMoment (windowPrime n) n k f g
         else 0) + (windowPrime n : ℚ)^6*e := by
  let p := windowPrime n
  let S := sixGateIntegralRing p
  let m := k-10*n-1
  choose v hv he using fun ℓ => isolatedPrincipal_prime_pow_six n k ℓ hk hsep f g hf hg
  let E : ℕ → ℚ := fun ℓ => ((ℓ+3).choose 4 : ℚ)*v ℓ *
    ((MvPolynomial.eval q) (zetaSymbol ℓ) - harmonicRegularPart p (ℓ+4) m)
  have hE (ℓ : ℕ) : E ℓ ∈ S := S.mul_mem
    (S.mul_mem (natCast_mem S _) (hv ℓ))
    (S.sub_mem (eval_zetaSymbol_mem p q hq ℓ) (harmonicRegularPart_mem p _ m hcut))
  refine ⟨∑ ℓ ∈ Icc 1 (poleOrder n k), E ℓ, S.sum_mem (fun ℓ _ => hE ℓ), ?_⟩
  unfold isolatedPoleContribution
  rw [map_sum, Finset.mul_sum]
  have hs : (if p ≤ m then isolatedSingularMoment p n k f g else 0) =
      ∑ ℓ ∈ Icc 1 (poleOrder n k),
        if p ≤ m then
          -(((ℓ+3).choose 4 : ℚ) * localPrincipal n k ℓ f g * (1/(p : ℚ)^(ℓ+4)))
        else 0 := by
    by_cases hh : p ≤ m <;> simp [hh, isolatedSingularMoment, Finset.sum_neg_distrib]
  change _ = (if p ≤ m then isolatedSingularMoment p n k f g else 0) + _
  rw [hs, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro ℓ _
  simp only [poleMomentTerm, map_mul, map_sub, MvPolynomial.eval_C]
  rw [lowerHarmonic_eq_harmonicCutoff, harmonicCutoff_split_at_prime p _ m hp.out.pos]
  by_cases hpm : p ≤ m
  · simp only [hpm, ite_true, E]
    rw [he ℓ]
    ring
  · simp only [hpm, ite_false, zero_add, E]
    rw [he ℓ]
    ring

theorem isolated_window_pole_order {n r : ℕ} (hr : r ≤ 16*n) :
    poleOrder n (center n-r) = 10 ∧ poleOrder n (center n+r) = 10 := by
  have H := congrArg Prod.fst (zone_poleOrders (by omega : r ≤ 39*n/2))
  simp only [zoneAt] at H
  have hm : poleOrder n (center n-r) = 10 := by
    split_ifs at H <;> simp_all [zonePoleMultiplicity]
  have hn : r ≤ center n := by unfold center; omega
  rw [poleOrder_center_sub n r hn] at hm ⊢
  rw [poleOrder_center_add n r]
  exact ⟨hm,hm⟩

private theorem pole_mem_of_order_pos {n k : ℕ} (h : 0 < poleOrder n k) :
    k ∈ kernelPoleSet n := by
  simpa only [kernelPoleSet_eq_poleList, List.mem_toFinset, poleOrder, List.count_pos_iff] using h

theorem isolated_window_poles_mem {n r : ℕ} (hr : r ≤ 16*n) :
    center n-r ∈ kernelPoleSet n ∧ center n+r ∈ kernelPoleSet n := by
  obtain ⟨h₁,h₂⟩ := isolated_window_pole_order hr
  exact ⟨pole_mem_of_order_pos (by omega),pole_mem_of_order_pos (by omega)⟩

private theorem isolatedWindow_diff_not_dvd {n k a : ℕ}
    (hlo : 25*n+1 ≤ k) (hhi : k ≤ 57*n+1) (ha : a ∈ (kernelPoleSet n).erase k) :
    ¬ (windowPrime n : ℤ) ∣ (a : ℤ)-k := by
  intro h
  obtain ⟨hak, ha⟩ := mem_erase.mp ha
  obtain ⟨hal,hau⟩ := kernel_pole_address_bounds n a ha
  have hnat : windowPrime n ∣ ((a : ℤ)-(k : ℤ)).natAbs := by
    exact_mod_cast Int.dvd_natAbs.mpr h
  have hpos : 0 < ((a : ℤ) - (k : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
  have hlt : ((a : ℤ) - (k : ℤ)).natAbs < windowPrime n := by unfold windowPrime; omega
  exact Nat.not_dvd_of_pos_of_lt hpos hlt hnat

theorem isolated_window_poles_separated {n r : ℕ} (hr : r ≤ 16*n) :
    (∀ a ∈ (kernelPoleSet n).erase (center n-r),
      ¬ (windowPrime n : ℤ) ∣ (a : ℤ)-(center n-r : ℕ)) ∧
    (∀ a ∈ (kernelPoleSet n).erase (center n+r),
      ¬ (windowPrime n : ℤ) ∣ (a : ℤ)-(center n+r : ℕ)) := by
  constructor <;> intro a ha <;> apply isolatedWindow_diff_not_dvd _ _ ha <;> unfold center <;> omega

theorem isolated_window_pair_split {n r : ℕ} [hp : Fact (windowPrime n).Prime]
    (hr : r ≤ 16*n) (q : Fin 4 → ℚ) (hq : ∀ a, q a ∈ sixGateIntegralRing (windowPrime n))
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    ∃ e : ℚ, e ∈ sixGateIntegralRing (windowPrime n) ∧
      isolatedPoleContribution n (center n-r) q f g +
          isolatedPoleContribution n (center n+r) q f g =
        (if 8*n+1 ≤ r then isolatedSingularMoment (windowPrime n) n (center n+r) f g
         else 0) + (windowPrime n : ℚ)^6*e := by
  obtain ⟨hk₁,hk₂⟩ := isolated_window_poles_mem hr
  obtain ⟨hs₁,hs₂⟩ := isolated_window_poles_separated hr
  have hc₁ := local_harmonic_p_gt n r
  have hc₂ : center n+r-10*n-1 < 2*windowPrime n := by unfold center windowPrime; omega
  obtain ⟨e₁,he₁,h₁⟩ := isolated_pole_contribution_split n _ q hq f g hf hg hk₁ hs₁
    (by have := hp.out.pos; omega)
  obtain ⟨e₂,he₂,h₂⟩ := isolated_pole_contribution_split n _ q hq f g hf hg hk₂ hs₂ hc₂
  rw [ite_eq_right (not_le_of_gt hc₁), zero_add] at h₁
  simp only [reflected_harmonic_p_iff n r] at h₂
  refine ⟨e₁+e₂, (sixGateIntegralRing (windowPrime n)).add_mem he₁ he₂, ?_⟩
  rw [h₁,h₂]
  ring

end OddZetaFour.G46.Padic
