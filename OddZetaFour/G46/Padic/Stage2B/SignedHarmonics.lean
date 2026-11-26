import OddZetaFour.G46.Padic.Stage2B.FoldedMoments

/-! Signed integer support of the reflected fourth-derivative harmonic sums. -/

noncomputable section
open Finset Polynomial

namespace OddZetaFour.G46.Padic

def signedHarmonicSum (S x : ℤ) (F : ℤ → ℚ) : ℚ :=
  (∑ u ∈ Ico (-S) x, F u) - ∑ u ∈ Ioc x S, F u

/-- Splitting the two reflected finite sums gives the common intervals,
the difference on the interval between the poles, and two endpoint terms. -/
theorem signedHarmonicSum_pair (S a b : ℤ) (h₁ : -S ≤ a) (h₂ : a < b) (h₃ : b ≤ S)
    (F G : ℤ → ℚ) :
    signedHarmonicSum S a F + signedHarmonicSum S b G =
      (∑ u ∈ Ico (-S) a, (F u+G u)) - (∑ u ∈ Ioc b S, (F u+G u)) +
        (∑ u ∈ Ioo a b, (G u-F u)) + G a - F b := by
  have hl := Finset.sum_union (s₁ := Ico (-S) a) (s₂ := Ico a b) (f := G)
    (Finset.disjoint_left.mpr (fun _ hu hv =>
      (not_lt_of_ge (mem_Ico.mp hv).1) (mem_Ico.mp hu).2))
  have hr := Finset.sum_union (s₁ := Ioc a b) (s₂ := Ioc b S) (f := F)
    (Finset.disjoint_left.mpr (fun _ hu hv =>
      (not_lt_of_ge (mem_Ioc.mp hu).2) (mem_Ioc.mp hv).1))
  have hleft : Ico (-S) a ∪ Ico a b = Ico (-S) b := by
    ext u; simp only [mem_union,mem_Ico]; omega
  have hright : Ioc a b ∪ Ioc b S = Ioc a S := by
    ext u; simp only [mem_union,mem_Ioc]; omega
  have hleftMid : Ico a b = insert a (Ioo a b) := by
    ext u; simp only [mem_insert,mem_Ico,mem_Ioo]; omega
  have hrightMid : Ioc a b = insert b (Ioo a b) := by
    ext u; simp only [mem_insert,mem_Ioc,mem_Ioo]; omega
  rw [hleft,hleftMid,sum_insert (by simp), add_comm (G a) (∑ u ∈ Ioo a b, G u)] at hl
  rw [hright,hrightMid,sum_insert (by simp), add_comm (F b) (∑ u ∈ Ioo a b, F u)] at hr
  unfold signedHarmonicSum
  rw [hl, hr, Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem sum_shift_right (S x : ℤ) (hx : x ≤ S) (F : ℤ → ℚ) :
    (∑ j ∈ Icc 1 (S-x).toNat, F (x+j)) = ∑ u ∈ Ioc x S, F u := by
  apply Finset.sum_bij (fun (j : ℕ) _ => x+(j : ℤ))
  · intro j hj
    simp only [mem_Icc,mem_Ioc] at hj ⊢
    omega
  · intro j _ k _ h
    omega
  · intro u hu
    simp only [mem_Ioc] at hu
    refine ⟨(u-x).toNat, ?_, ?_⟩
    · simp only [mem_Icc]; omega
    · omega
  · intros; rfl

theorem sum_shift_left (S x : ℤ) (hx : -S ≤ x) (F : ℤ → ℚ) :
    (∑ j ∈ Icc 1 (S+x).toNat, F (x-j)) = ∑ u ∈ Ico (-S) x, F u := by
  apply Finset.sum_bij (fun (j : ℕ) _ => x-(j : ℤ))
  · intro j hj
    simp only [mem_Icc,mem_Ico] at hj ⊢
    omega
  · intro j _ k _ h
    omega
  · intro u hu
    simp only [mem_Ico] at hu
    refine ⟨(x-u).toNat, ?_, ?_⟩
    · simp only [mem_Icc]; omega
    · omega
  · intros; rfl

/-- The fourth Hasse derivative of a pole's rational principal part, evaluated
away from that pole in centered integer coordinates. -/
def principalFourthAt (n : ℕ) (f g : ℚ[X]) (k : ℕ) (u : ℤ) : ℚ :=
  ∑ ℓ ∈ Icc 1 (poleOrder n k),
    ((ℓ+3).choose 4 : ℚ) * localPrincipal n k ℓ f g *
      (1/((u : ℚ)-(centeredPole n k : ℚ))^(ℓ+4))

def pairedZetaMoment (n : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X]) (k : ℕ) : ℚ :=
  ∑ ℓ ∈ Icc 1 (poleOrder n k),
    ((ℓ+3).choose 4 : ℚ) * localPrincipal n k ℓ f g *
      ((1+reflectedSign ℓ) * MvPolynomial.eval q (zetaSymbol ℓ))

theorem pairedPoleMoment_signed (n : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X])
    (hf : f.comp (-X) = f) (hg : g.comp (-X) = g) {k : ℕ} (hk : k ∈ kernelPoleSet n) :
    pairedPoleMoment n q f g k = pairedZetaMoment n q f g k +
      signedHarmonicSum (31*n) (centeredPole n k) (principalFourthAt n f g k) := by
  let x := centeredPole n k
  let S : ℤ := 31*n
  let a := k-10*n-1
  let b := kernelReflectedPole n k-10*n-1
  have ha : a = (S-x).toNat := by
    have h := cutoff_eq_centered n k hk
    exact (congrArg Int.toNat h)
  have hb : b = (S+x).toNat := by
    have hk' := (kernel_pole_mem_reflection n k).mpr hk
    have h := cutoff_eq_centered n (kernelReflectedPole n k) hk'
    rw [centeredPole_reflection n k hk] at h
    simpa [b,S,x,sub_neg_eq_add] using congrArg Int.toNat h
  have hxR : x ≤ S := by
    have hbnd := (mem_kernelPoleSet_iff n k).mp hk
    unfold x S centeredPole center
    push_cast
    omega
  have hxL : -S ≤ x := by
    have hbnd := (mem_kernelPoleSet_iff n k).mp hk
    unfold x S centeredPole center
    push_cast
    omega
  have hh (ℓ : ℕ) : lowerHarmonic (ℓ+4) a + reflectedSign ℓ * lowerHarmonic (ℓ+4) b =
      (∑ u ∈ Ioc x S, 1/((u : ℚ) - (x : ℚ))^(ℓ+4)) -
        ∑ u ∈ Ico (-S) x, 1/((u : ℚ) - (x : ℚ))^(ℓ+4) := by
    rw [lowerHarmonic_reflected_recenter ℓ a b (x : ℚ), ha, hb]
    have h₁ := sum_shift_right S x hxR (fun u => 1/((u : ℚ) - (x : ℚ))^(ℓ+4))
    have h₂ := sum_shift_left S x hxL (fun u => 1/((u : ℚ) - (x : ℚ))^(ℓ+4))
    push_cast at h₁ h₂
    rw [h₁,h₂]
  change pairedPoleMoment n q f g k = pairedZetaMoment n q f g k +
    signedHarmonicSum S x (principalFourthAt n f g k)
  unfold pairedPoleMoment pairedZetaMoment signedHarmonicSum principalFourthAt
  rw [Finset.sum_comm (s := Ico (-S) x), Finset.sum_comm (s := Ioc x S)]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  rw [poleMomentTerm,poleMomentTerm,localPrincipal_reflected n k ℓ f g hf hg hk (mem_Icc.mp hℓ).2]
  simp only [map_add,map_mul,map_sub,MvPolynomial.eval_C]
  have hlin := hh ℓ
  change lowerHarmonic (ℓ+4) (k-10*n-1) +
    reflectedSign ℓ*lowerHarmonic (ℓ+4) (kernelReflectedPole n k-10*n-1) = _ at hlin
  linear_combination -(((ℓ+3).choose 4 : ℚ)*localPrincipal n k ℓ f g)*hlin

end OddZetaFour.G46.Padic
