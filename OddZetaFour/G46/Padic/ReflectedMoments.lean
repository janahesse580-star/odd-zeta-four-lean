import OddZetaFour.G46.Identity.Evaluation

/-! Exact reflected-pole expressions for the frozen power-basis moments.
The finite harmonic intervals are kept explicit for the local p-adic analysis. -/

noncomputable section

namespace OddZetaFour.G46.Padic

open Polynomial Finset

/-- The centered coordinate of the pole with address `k`. -/
def centeredPole (n k : ℕ) : ℤ := (center n : ℤ) - k

theorem centeredPole_reflection (n k : ℕ) (hk : k ∈ kernelPoleSet n) :
    centeredPole n (kernelReflectedPole n k) = -centeredPole n k := by
  have hb := (kernel_pole_address_bounds n k hk).2
  simp only [centeredPole, kernelReflectedPole, Nat.cast_sub (by omega : k ≤ 82*n+2)]
  unfold center
  push_cast
  ring

theorem cutoff_eq_centered (n k : ℕ) (hk : k ∈ kernelPoleSet n) :
    ((k-10*n-1 : ℕ) : ℤ) = 31*(n : ℤ) - centeredPole n k := by
  have hb := (kernel_pole_address_bounds n k hk).1
  rw [Nat.cast_sub (by omega : 1 ≤ k-10*n), Nat.cast_sub (by omega : 10*n ≤ k)]
  unfold centeredPole center
  push_cast
  ring

/-- Splitting the harmonic truncation keeps the unmatched interval explicit. -/
theorem lowerHarmonic_split (s a b : ℕ) (hab : a ≤ b) :
    lowerHarmonic s b = lowerHarmonic s a +
      ∑ j ∈ Ioc a b, 1/(j : ℚ)^s := by
  have hd : Disjoint (Icc 1 a) (Ioc a b) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (not_lt_of_ge (mem_Icc.mp hi).2) (mem_Ioc.mp hj).1
  have hu : Icc 1 a ∪ Ioc a b = Icc 1 b := by
    ext i
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  unfold lowerHarmonic
  rw [← hu, Finset.sum_union hd]

/-- The sign of the principal coefficient under odd reflection. -/
def reflectedSign (ℓ : ℕ) : ℚ := (-1)^(ℓ+1)

private theorem reflected_reciprocal (ℓ : ℕ) (j : ℚ) :
    reflectedSign ℓ * (1/j^(ℓ+4)) = -(1/(-j)^(ℓ+4)) := by
  rcases Nat.even_or_odd ℓ with h | h
  · have h' : Even (ℓ+4) := by
      obtain ⟨a, ha⟩ := h
      exact ⟨a+2, by omega⟩
    simp [reflectedSign, pow_succ (-1 : ℚ) ℓ, h.neg_one_pow, neg_pow, h'.neg_one_pow]
  · have h' : Odd (ℓ+4) := by
      obtain ⟨a, ha⟩ := h
      exact ⟨a+2, by omega⟩
    simp [reflectedSign, pow_succ (-1 : ℚ) ℓ, h.neg_one_pow, neg_pow, h'.neg_one_pow]

/-- The reflected cutoff, when recentered at the same signed pole, is a
negative-lattice sum with a minus sign. -/
theorem lowerHarmonic_reflected_recenter (ℓ a b : ℕ) (x : ℚ) :
    lowerHarmonic (ℓ+4) a + reflectedSign ℓ * lowerHarmonic (ℓ+4) b =
      (∑ j ∈ Icc 1 a, 1/((x+j)-x)^(ℓ+4)) -
      (∑ j ∈ Icc 1 b, 1/((x-j)-x)^(ℓ+4)) := by
  have hp (j : ℕ) : (x+(j : ℚ))-x = (j : ℚ) := by ring
  have hm (j : ℕ) : (x-(j : ℚ))-x = -(j : ℚ) := by ring
  simp only [hp, hm]
  unfold lowerHarmonic
  simp only [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact reflected_reciprocal ℓ j

/-- The original G46 affine contribution at one pole and order. -/
def poleMomentTerm (n : ℕ) (f g : ℚ[X]) (k ℓ : ℕ) : FourPolynomial :=
  MvPolynomial.C ((ℓ+3).choose 4 * localPrincipal n k ℓ f g) *
    (zetaSymbol ℓ - MvPolynomial.C (lowerHarmonic (ℓ+4) (k-10*n-1)))

private theorem poleOrder_reflection (n k : ℕ) :
    poleOrder n (kernelReflectedPole n k) = poleOrder n k := by
  simpa only [kernelPoleOrder_eq_poleOrder] using kernel_pole_order_reflection n k

/-- Averaging the original pole sum with its reflected ordering handles
the fixed central pole exactly once. -/
theorem fourEntry_reflected_sum (n : ℕ) (f g : ℚ[X]) :
    fourEntry n f g =
      MvPolynomial.C (1/2 : ℚ) *
        ∑ k ∈ kernelPoleSet n, ∑ ℓ ∈ Icc 1 (poleOrder n k),
          (poleMomentTerm n f g k ℓ + poleMomentTerm n f g (kernelReflectedPole n k) ℓ) := by
  let S := ∑ k ∈ kernelPoleSet n, ∑ ℓ ∈ Icc 1 (poleOrder n k), poleMomentTerm n f g k ℓ
  have he : fourEntry n f g = S := by
    simp only [fourEntry, S, kernelPoleSet_eq_poleList, poleMomentTerm]
  have hr : (∑ k ∈ kernelPoleSet n, ∑ ℓ ∈ Icc 1 (poleOrder n k),
      poleMomentTerm n f g (kernelReflectedPole n k) ℓ) = S := by
    let F := fun a : ℕ => ∑ ℓ ∈ Icc 1 (poleOrder n a), poleMomentTerm n f g a ℓ
    have hs := kernel_sum_reflection n F
    simpa only [F, S, poleOrder_reflection] using hs
  rw [he]
  simp only [Finset.sum_add_distrib]
  rw [hr]
  change S = MvPolynomial.C (1/2 : ℚ) * (S+S)
  have htwo : (2 : FourPolynomial) = MvPolynomial.C (2 : ℚ) :=
    (map_natCast (MvPolynomial.C : ℚ →+* FourPolynomial) 2).symm
  rw [← two_mul, htwo, ← mul_assoc, ← MvPolynomial.C_mul]
  norm_num

theorem Hpow_reflected_sum (n : ℕ) (i j : Fin (fourRank n)) :
    Hpow n i j =
      MvPolynomial.C (1/2 : ℚ) *
        ∑ k ∈ kernelPoleSet n, ∑ ℓ ∈ Icc 1 (poleOrder n k),
          (poleMomentTerm n (X^(2*i.val)) (X^(2*j.val)) k ℓ +
           poleMomentTerm n (X^(2*i.val)) (X^(2*j.val)) (kernelReflectedPole n k) ℓ) :=
  fourEntry_reflected_sum n _ _

end OddZetaFour.G46.Padic


