import OddZetaFour.G46.Padic.Stage2B.SignedHarmonics
import OddZetaFour.G46.Padic.Stage2B.AliasSeparation
import OddZetaFour.G46.Padic.Stage2B.PairHarmonic

/-! The common harmonic part of an actual pair of G46 collision poles. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Padic

private theorem inverse_intCast_integral {p : ℕ} [Fact p.Prime] {z : ℤ}
    (h : ¬(p : ℤ) ∣ z) : ((z : ℚ)⁻¹) ∈ sixGateIntegralRing p := by
  have hz : z ≠ 0 := fun e => h (e ▸ dvd_zero _)
  apply sixGateIntegralRing_inv_of_unit p _ (by exact_mod_cast hz)
  rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd h]
  rfl

theorem principalFourthAt_eq_Hasse (n : ℕ) (f g : ℚ[X]) (k : ℕ) (u : ℤ) :
    principalFourthAt n f g k u =
      principalHasseFour ((u : ℚ)-center n) (-(k : ℚ)) (poleOrder n k)
        (fun i => localPrincipal n k (i.val+1) f g) := by
  unfold principalFourthAt principalHasseFour
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => localPrincipal n k (i+1) f g *
    (((i+1+3).choose 4 : ℚ)/((u : ℚ)-center n - -(k : ℚ))^(i+1+4))) (poleOrder n k)]
  apply Finset.sum_bij (fun ℓ _ => ℓ-1)
  · intro ℓ hℓ
    have hh := Finset.mem_Icc.mp hℓ
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb h
    have h₁ := (mem_Icc.mp ha).1
    have h₂ := (mem_Icc.mp hb).1
    omega
  · intro i hi
    exact ⟨i+1,mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩,by omega⟩
  · intro ℓ hℓ
    have h₁ := (mem_Icc.mp hℓ).1
    have he : ℓ-1+1 = ℓ := by omega
    have hr : ((u : ℚ) - (centeredPole n k : ℚ)) = (u : ℚ)-center n - -(k : ℚ) := by
      simp only [centeredPole,Int.cast_sub,Int.cast_natCast]
      ring
    rw [he,hr]
    ring

/-- Each ordinary centered integer contributes a p^6-integral sum of the
two genuine principal-part fourth Hasse derivatives. -/
theorem actual_collision_common_fourth (n : ℕ) [hp : Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (hr : 16*n < r.val)
    (u : ℤ) (hu : -31*(n : ℤ) ≤ u ∧ u ≤ 31*(n : ℤ))
    (hua : u ≠ (r.val : ℤ)-windowPrime n) (hub : u ≠ (r.val : ℤ))
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    ∃ y : ℚ, y ∈ sixGateIntegralRing (windowPrime n) ∧
      principalFourthAt n f g (center n+(windowPrime n-r.val)) u +
        principalFourthAt n f g (center n-r.val) u = (windowPrime n : ℚ)^6*y := by
  let p := windowPrime n
  let a : ℤ := (r.val : ℤ)-p
  let b : ℤ := r.val
  let k := center n+(p-r.val)
  let l := center n-r.val
  let x := (u : ℚ)-center n
  have hrl : r.val ≤ 39*n/2 := by have := r.isLt; omega
  have hrp : r.val ≤ p := by unfold p windowPrime; omega
  have hrc : r.val ≤ center n := by unfold center; omega
  have hkl : k ≠ l := by unfold k l p windowPrime center; omega
  obtain ⟨hl,hk⟩ := collisionPole_addresses hrl hr
  have hsep (t : ℕ) (ht : t ∈ kernelPoleSet n) (htk : t ≠ k) (htl : t ≠ l) :=
    collisionPole_far_noncongruent hrl hr ht htl htk
  obtain ⟨hda,hdb⟩ := collisionSample_far hrl hr hu hua hub
  have hxa : x - (-(k : ℚ)) = ((u-a : ℤ) : ℚ) := by
    dsimp [x,k,a]
    push_cast [Nat.cast_sub hrp]
    ring
  have hxb : x - (-(l : ℚ)) = ((u-b : ℤ) : ℚ) := by
    dsimp [x,l,b]
    push_cast [Nat.cast_sub hrc]
    ring
  have hxa0 : x ≠ -(k : ℚ) := by
    intro h
    rw [h,sub_self] at hxa
    have he : (u-a : ℤ) = 0 := by exact_mod_cast hxa.symm
    exact hua (sub_eq_zero.mp he)
  have hxb0 : x ≠ -(l : ℚ) := by
    intro h
    rw [h,sub_self] at hxb
    have he : (u-b : ℤ) = 0 := by exact_mod_cast hxb.symm
    exact hub (sub_eq_zero.mp he)
  have hx : x ∈ sixGateIntegralRing p :=
    (sixGateIntegralRing p).sub_mem (intCast_mem _ _) (natCast_mem _ _)
  have hka (t : ℕ) (ht : t ∈ ((kernelPoleSet n).erase k).erase l) :
      ¬ (p : ℤ) ∣ (t : ℤ)-k :=
    (hsep t (mem_erase.mp (mem_erase.mp ht).2).2
      (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1).2
  have hkb (t : ℕ) (ht : t ∈ ((kernelPoleSet n).erase l).erase k) :
      ¬ (p : ℤ) ∣ (t : ℤ)-l :=
    (hsep t (mem_erase.mp (mem_erase.mp ht).2).2
      (mem_erase.mp ht).1 (mem_erase.mp (mem_erase.mp ht).2).1).1
  have hUa : (x-(-(k : ℚ)))⁻¹ ∈ sixGateIntegralRing p := by
    rw [hxa]
    exact inverse_intCast_integral hda
  have hUb : (x-(-(l : ℚ)))⁻¹ ∈ sixGateIntegralRing p := by
    rw [hxb]
    exact inverse_intCast_integral hdb
  rw [principalFourthAt_eq_Hasse,principalFourthAt_eq_Hasse]
  exact frozen_pair_HasseFour_prime_pow_six n k l hk hl hkl hka hkb f g hf hg x hx hxa0 hxb0 hUa hUb

private theorem sum_gives_sixth_power {p : ℕ} [Fact p.Prime]
    (s : Finset ℤ) (F : ℤ → ℚ)
    (hF : ∀ u ∈ s, ∃ y : ℚ, y ∈ sixGateIntegralRing p ∧ F u = (p : ℚ)^6*y) :
    ∃ y : ℚ, y ∈ sixGateIntegralRing p ∧ (∑ u ∈ s, F u) = (p : ℚ)^6*y := by
  choose y hmem heq using hF
  let v : ℤ → ℚ := fun u => if hu : u ∈ s then y u hu else 0
  refine ⟨∑ u ∈ s, v u, (sixGateIntegralRing p).sum_mem ?_, ?_⟩
  · intro u hu
    simpa [v,hu] using hmem u hu
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    simpa [v,hu] using heq u hu

def collisionBoundaryHarmonic (a b : ℤ) (F G : ℤ → ℚ) : ℚ :=
  (∑ u ∈ Ioo a b, -2*F u) + G a - F b

/-- Keep only the unmatched interval and the two resonant endpoints of
the two genuine reflected harmonic sums. All common terms are in p^6 S. -/
theorem actual_collision_fold_harmonic_split (n : ℕ) [Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (hr : 16*n < r.val) (q : Fin 4 → ℚ)
    (f g : ℚ[X]) (hfe : f.comp (-X) = f) (hge : g.comp (-X) = g)
    (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    let a : ℤ := (r.val : ℤ)-windowPrime n
    let b : ℤ := r.val
    let k := center n+(windowPrime n-r.val)
    let l := center n-r.val
    ∃ y : ℚ, y ∈ sixGateIntegralRing (windowPrime n) ∧
      foldedMoment n q f g r = pairedZetaMoment n q f g k + pairedZetaMoment n q f g l +
        collisionBoundaryHarmonic a b (principalFourthAt n f g k) (principalFourthAt n f g l) +
        (windowPrime n : ℚ)^6*y := by
  let p := windowPrime n
  let a : ℤ := (r.val : ℤ)-p
  let b : ℤ := r.val
  let k := center n+(p-r.val)
  let l := center n-r.val
  let F := principalFourthAt n f g k
  let G := principalFourthAt n f g l
  let S : ℤ := 31*n
  have hrl : r.val ≤ 39*n/2 := by have := r.isLt; omega
  have hrp : r.val ≤ p := by unfold p windowPrime; omega
  have hrc : r.val ≤ center n := by unfold center; omega
  obtain ⟨hl,hk⟩ := collisionPole_addresses hrl hr
  have hcl : centeredPole n l = b := by
    unfold centeredPole l b
    rw [Nat.cast_sub hrc]
    ring
  have hck : centeredPole n k = a := by
    unfold centeredPole k a
    rw [Nat.cast_add,Nat.cast_sub hrp]
    ring
  have hab : a < b := by unfold a b p windowPrime; push_cast; omega
  have haS : -S ≤ a := by unfold a S p windowPrime; push_cast; omega
  have hbS : b ≤ S := by unfold b S; omega
  have hpoint (u : ℤ) (hu : -S ≤ u ∧ u ≤ S) (ha : u ≠ a) (hb : u ≠ b) :
      ∃ y : ℚ, y ∈ sixGateIntegralRing p ∧ F u+G u = (p : ℚ)^6*y :=
    actual_collision_common_fourth n r hr u hu ha hb f g hf hg
  obtain ⟨yl,hyl,hel⟩ := sum_gives_sixth_power (Ico (-S) a) (fun u => F u+G u) <| by
    intro u hu
    obtain ⟨lo,hi⟩ := mem_Ico.mp hu
    exact hpoint u ⟨lo,by omega⟩ (by omega) (by omega)
  obtain ⟨yr,hyr,her⟩ := sum_gives_sixth_power (Ioc b S) (fun u => F u+G u) <| by
    intro u hu
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hu
    exact hpoint u ⟨by omega,hi⟩ (by omega) (by omega)
  obtain ⟨ym,hym,hem⟩ := sum_gives_sixth_power (Ioo a b) (fun u => F u+G u) <| by
    intro u hu
    obtain ⟨lo,hi⟩ := mem_Ioo.mp hu
    exact hpoint u ⟨by omega,by omega⟩ (by omega) (by omega)
  have hmid : (∑ u ∈ Ioo a b, (G u-F u)) =
      (∑ u ∈ Ioo a b, (F u+G u)) + ∑ u ∈ Ioo a b, -2*F u := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  refine ⟨yl-yr+ym, (sixGateIntegralRing p).add_mem ((sixGateIntegralRing p).sub_mem hyl hyr) hym, ?_⟩
  change foldedMoment n q f g r = _ + (p : ℚ)^6*(yl-yr+ym)
  rw [foldedMoment_collision n q f g r hr]
  change pairedPoleMoment n q f g l + pairedPoleMoment n q f g k = _
  rw [pairedPoleMoment_signed n q f g hfe hge hl,pairedPoleMoment_signed n q f g hfe hge hk,hcl,hck]
  have hpairs := signedHarmonicSum_pair S a b haS hab hbS F G
  rw [hmid,hel,her,hem] at hpairs
  unfold collisionBoundaryHarmonic
  linear_combination hpairs

end OddZetaFour.G46.Padic
