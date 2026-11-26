import OddZetaFour.G46.Padic.ReflectedPrincipal
import OddZetaFour.G46.Padic.WindowHermite

/-! The exact contribution of each folded radius to the actual power-basis matrix. -/

noncomputable section
open Finset Polynomial

namespace OddZetaFour.G46.Padic

theorem mem_kernelPoleSet_iff (n k : ℕ) :
    k ∈ kernelPoleSet n ↔ 18*n+1 ≤ k ∧ k ≤ 64*n+1 := by
  refine ⟨kernel_pole_address_bounds n k, ?_⟩
  rintro ⟨hlo,hhi⟩
  simp only [kernelPoleSet, List.mem_toFinset, kernelPoleList, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_range]
  refine ⟨0, k-(18*n+1), ?_, ?_⟩ <;> norm_num [offsets] <;> omega

def unsignedPoleRadius (n k : ℕ) : ℕ := max (k-center n) (center n-k)

def foldedPoleRadius (n k : ℕ) : ℕ :=
  min (unsignedPoleRadius n k) (windowPrime n-unsignedPoleRadius n k)

def polesInFold (n r : ℕ) : Finset ℕ := (kernelPoleSet n).filter fun k => foldedPoleRadius n k = r

theorem unsignedPoleRadius_le (n : ℕ) {k : ℕ} (hk : k ∈ kernelPoleSet n) :
    unsignedPoleRadius n k ≤ 23*n := by
  have h := (mem_kernelPoleSet_iff n k).mp hk
  unfold unsignedPoleRadius center
  exact max_le (by omega) (by omega)

theorem foldedPoleRadius_le (n : ℕ) [hp : Fact (windowPrime n).Prime]
    {k : ℕ} (hk : k ∈ kernelPoleSet n) :
    foldedPoleRadius n k ≤ 39*n/2 := by
  have h := unsignedPoleRadius_le n hk
  have he := window_even hp.out
  unfold foldedPoleRadius windowPrime
  rw [min_def]
  split <;> omega

theorem mem_polesInFold_iff {n r k : ℕ} (hr : r ≤ 39*n/2) :
    k ∈ polesInFold n r ↔
      k = center n-r ∨ k = center n+r ∨
        16*n < r ∧ (k = center n-(windowPrime n-r) ∨ k = center n+(windowPrime n-r)) := by
  simp only [polesInFold, mem_filter, mem_kernelPoleSet_iff, foldedPoleRadius,
    unsignedPoleRadius, windowPrime, center, min_def, max_def]
  split_ifs <;> omega

theorem sum_poles_by_fold {R : Type*} [AddCommMonoid R] (n : ℕ) [Fact (windowPrime n).Prime]
    (f : ℕ → R) :
    (∑ k ∈ kernelPoleSet n, f k) =
      ∑ r : FoldedRadius n, ∑ k ∈ polesInFold n r.val, f k := by
  change _ = ∑ r : Fin (39*n/2+1), (fun u : ℕ => ∑ k ∈ polesInFold n u, f k) r.val
  rw [Fin.sum_univ_eq_sum_range (fun u => ∑ k ∈ polesInFold n u, f k) (39*n/2+1)]
  exact (Finset.sum_fiberwise_of_maps_to (g := foldedPoleRadius n)
    (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (foldedPoleRadius_le n hk))) f).symm

/-- The sum of a pole contribution and its reflected contribution, before
the outer factor of 1/2. -/
def pairedPoleMoment (n : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X]) (k : ℕ) : ℚ :=
  ∑ ℓ ∈ Icc 1 (poleOrder n k), MvPolynomial.eval q
    (poleMomentTerm n f g k ℓ + poleMomentTerm n f g (kernelReflectedPole n k) ℓ)

theorem pairedPoleMoment_reflection (n : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X])
    {k : ℕ} (hk : k ∈ kernelPoleSet n) :
    pairedPoleMoment n q f g (kernelReflectedPole n k) = pairedPoleMoment n q f g k := by
  have hm : poleOrder n (kernelReflectedPole n k) = poleOrder n k := by
    simpa only [kernelPoleOrder_eq_poleOrder] using kernel_pole_order_reflection n k
  simp only [pairedPoleMoment, hm, kernel_pole_reflection_involutive n k hk, add_comm]

/-- The group of actual G46 moments at one folded radius. The central pole
survives the reflection average exactly once. -/
def foldedMoment (n : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X]) (r : FoldedRadius n) : ℚ :=
  (1/2 : ℚ) * ∑ k ∈ polesInFold n r.val, pairedPoleMoment n q f g k

theorem Hpow_eval_eq_foldedMoments (n : ℕ) [Fact (windowPrime n).Prime]
    (q : Fin 4 → ℚ) (i j : Fin (fourRank n)) :
    ((Hpow n).map (MvPolynomial.eval q)) i j =
      ∑ r : FoldedRadius n, foldedMoment n q (X^(2*i.val)) (X^(2*j.val)) r := by
  change MvPolynomial.eval q (Hpow n i j) = _
  rw [Hpow_reflected_sum, map_mul, MvPolynomial.eval_C, map_sum]
  simp_rw [map_sum]
  change (1/2 : ℚ) * (∑ k ∈ kernelPoleSet n,
    pairedPoleMoment n q (X^(2*i.val)) (X^(2*j.val)) k) = _
  rw [sum_poles_by_fold, mul_sum]
  rfl

theorem foldedMoment_center (n : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X])
    (r : FoldedRadius n) (hr : r.val = 0) :
    foldedMoment n q f g r = (1/2 : ℚ) * pairedPoleMoment n q f g (center n) := by
  have h : polesInFold n r.val = {center n} := by
    ext k
    rw [mem_polesInFold_iff (by have := r.isLt; omega), hr]
    simp
  simp [foldedMoment,h]

private theorem pairedPoleMoment_center_add (n : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X])
    (s : ℕ) (hs : s ≤ 23*n) :
    pairedPoleMoment n q f g (center n+s) = pairedPoleMoment n q f g (center n-s) := by
  have hk : center n-s ∈ kernelPoleSet n := (mem_kernelPoleSet_iff _ _).mpr (by unfold center; omega)
  have h : kernelReflectedPole n (center n-s) = center n+s := by
    unfold kernelReflectedPole center
    omega
  rw [← h]
  exact pairedPoleMoment_reflection n q f g hk

theorem foldedMoment_isolated (n : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X])
    (r : FoldedRadius n) (hpos : 0 < r.val) (hiso : r.val ≤ 16*n) :
    foldedMoment n q f g r = pairedPoleMoment n q f g (center n-r.val) := by
  have h : polesInFold n r.val = {center n-r.val, center n+r.val} := by
    ext k
    rw [mem_polesInFold_iff (by have := r.isLt; omega)]
    simp [show ¬16*n < r.val by omega]
  have hne : center n-r.val ∉ ({center n+r.val} : Finset ℕ) := by
    simp only [mem_singleton]
    unfold center
    omega
  rw [foldedMoment, h, sum_insert hne, sum_singleton,
    pairedPoleMoment_center_add n q f g r.val (by omega)]
  ring

theorem foldedMoment_collision (n : ℕ) (q : Fin 4 → ℚ) (f g : ℚ[X])
    (r : FoldedRadius n) (halias : 16*n < r.val) :
    foldedMoment n q f g r = pairedPoleMoment n q f g (center n-r.val) +
      pairedPoleMoment n q f g (center n+(windowPrime n-r.val)) := by
  let c := center n
  let s := windowPrime n-r.val
  have hr := r.isLt
  have hs : s ≤ 23*n := by unfold s windowPrime; omega
  have h : polesInFold n r.val = {c-r.val,c+r.val,c-s,c+s} := by
    ext k
    rw [mem_polesInFold_iff (by omega)]
    simp [c,s,halias]
  have h₁ : c-r.val ∉ ({c+r.val,c-s,c+s} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    unfold c s windowPrime center
    omega
  have h₂ : c+r.val ∉ ({c-s,c+s} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    unfold c s windowPrime center
    omega
  have h₃ : c-s ∉ ({c+s} : Finset ℕ) := by
    simp only [mem_singleton]
    unfold c s windowPrime center
    omega
  rw [foldedMoment,h,sum_insert h₁,sum_insert h₂,sum_insert h₃,sum_singleton]
  have hn : pairedPoleMoment n q f g (c+r.val) = pairedPoleMoment n q f g (c-r.val) :=
    pairedPoleMoment_center_add n q f g r.val (by omega)
  have ha : pairedPoleMoment n q f g (c+s) = pairedPoleMoment n q f g (c-s) :=
    pairedPoleMoment_center_add n q f g s hs
  change (1/2 : ℚ) * _ = pairedPoleMoment n q f g (c-r.val) + pairedPoleMoment n q f g (c+s)
  rw [hn,← ha]
  ring

end OddZetaFour.G46.Padic
