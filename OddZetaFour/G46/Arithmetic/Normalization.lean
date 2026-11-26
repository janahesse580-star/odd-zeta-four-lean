import OddZetaFour.G46.Padic.Zones
import OddZetaSix.SixTaylor

/-! First-layer valuation of the actual factorial normalization in each band. -/

noncomputable section
open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem rat_padic_product {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, padicValRat.mul
      (hf i (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hs), ih hs]

/-- On the first prime layer each factorial contributes one floor term.
The pole and zero arrays here are the actual arrays of the frozen ladder. -/
theorem normalization_first_layer (n p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hlarge : 46*n < p^2) :
    padicValRat p (normalization n) =
      (∑ b : Fin 10, (((46-2*offsets b)*n / p : ℕ) : ℤ)) -
        2*(∑ b : Fin 5, ((zeroLength b*n / p : ℕ) : ℤ)) := by
  have h2 : padicValRat p (2 : ℚ) = 0 := by
    have hval : padicValNat p 2 = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    simpa [hval] using (padicValRat_of_nat (p := p) 2).symm
  have hd (b : Fin 10) : (46-2*offsets b)*n < p^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.sub_le _ _)) hlarge
  have hz (b : Fin 5) : zeroLength b*n < p^2 := by
    apply lt_of_le_of_lt _ hlarge
    apply Nat.mul_le_mul_right
    rw [Padic.zone_zeroLengths]
    fin_cases b <;> decide
  unfold normalization
  rw [padicValRat.div (by positivity) (by positivity), padicValRat.mul (by positivity)
    (by positivity), h2, zero_add, rat_padic_product _ _ _ (fun _ _ => by positivity),
    rat_padic_product _ _ _ (fun _ _ => by positivity), Finset.mul_sum]
  simp_rw [padicValRat.pow, padicValRat_factorial_lt_sq p _ (hd _)]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [padicValRat_factorial_lt_sq p _ (hz b)]
  norm_num

end OddZetaFour.G46.Arithmetic
