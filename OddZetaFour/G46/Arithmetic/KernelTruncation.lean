import OddZetaFour.G46.Arithmetic.KernelWeights

/-! Factoring out the actual staircase zero multiplicity at an evaluation node. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

def cutZeroCount {ι : Type*} (s : Finset ι) (c : ι → ℤ) : ℕ :=
  (s.filter (fun i => c i = 0)).card

def stripZeroFactors {ι : Type*} (s : Finset ι) (c : ι → ℤ) : ℚ[X] :=
  ∏ i ∈ s.filter (fun i => c i ≠ 0), (X+C (c i : ℚ))

/-- Multiplicity supplied by the ten staircase blocks at an integral
evaluation point. The central factor can only add further vanishing. -/
def kernelEvalZeroCount (n : ℕ) (t : ℤ) : ℕ :=
  ∑ b : Fin 5, (cutZeroCount (range (zeroLength b*n)) (leftFactorConstant n b t)+
    cutZeroCount (range (zeroLength b*n)) (rightFactorConstant n b t))

theorem stripped_kernel_numerator_weighted (n p : ℕ) [Fact p.Prime] (t : ℤ) :
    let β := padicValRat p (normalization n)
    let e := kernelEvalZeroCount n t
    ∃ A : ℚ[X], taylor (t : ℚ) (C (normalization n)*numerator n) = X^e*A ∧
      PolyWeighted p A (β+(numeratorAliasCount n p t : ℤ)-(e : ℤ)) 1 ∧
      PolyWeighted p A β 0 := by
  let s := fun b : Fin 5 => range (zeroLength b*n)
  let l := fun b => leftFactorConstant n b t
  let r := fun b => rightFactorConstant n b t
  let c := fun b => cutZeroCount (s b) (l b)+cutZeroCount (s b) (r b)
  let A := fun b => stripZeroFactors (s b) (l b) * stripZeroFactors (s b) (r b)
  let β := padicValRat p (normalization n)
  let Z : ℚ[X] := X+C (((t+(center n : ℤ)) : ℤ) : ℚ)
  have hTaylor (b : Fin 5) :
      taylor (t : ℚ) (leftZeroBlock n b*rightZeroBlock n b) = X^(c b)*A b := by
    obtain ⟨hl,_,_⟩ := strip_linear_exact_zeros p (s b) (l b)
    obtain ⟨hr,_,_⟩ := strip_linear_exact_zeros p (s b) (r b)
    rw [taylor_mul, leftBlockTaylor, rightBlockTaylor]
    change (∏ j ∈ s b, (X+C (l b j : ℚ)))*(∏ j ∈ s b, (X+C (r b j : ℚ))) = _
    rw [hl,hr]
    unfold c A cutZeroCount stripZeroFactors
    rw [pow_add]
    ring
  have hprod :
      taylor (t : ℚ) (∏ b : Fin 5, leftZeroBlock n b * rightZeroBlock n b) =
        X^(kernelEvalZeroCount n t) * ∏ b : Fin 5, A b := by
    change (taylorAlgHom (t : ℚ)) (∏ b : Fin 5, leftZeroBlock n b * rightZeroBlock n b) = _
    rw [map_prod]
    simp only [taylorAlgHom_apply, hTaylor, prod_mul_distrib, prod_pow_eq_pow_sum]
    congr 2
  have hZ : taylor (t : ℚ) (X+C (center n : ℚ)) = Z := by
    rw [map_add, taylor_X, taylor_C, add_assoc, ← C_add]
    simp [Z]
  refine ⟨C (normalization n)*Z*(∏ b : Fin 5, A b), ?_, ?_, ?_⟩
  · rw [taylor_mul, taylor_C, numerator, taylor_mul, hprod, hZ]
    ring
  · have W : PolyWeighted p (∏ b : Fin 5, A b)
        ((numeratorAliasCount n p t : ℤ)-(kernelEvalZeroCount n t : ℤ)) 1 := by
      unfold numeratorAliasCount kernelEvalZeroCount
      push_cast
      rw [← sum_sub_distrib]
      apply polyWeighted_prod
      intro b _
      obtain ⟨_,hl,_⟩ := strip_linear_exact_zeros p (s b) (l b)
      obtain ⟨_,hr,_⟩ := strip_linear_exact_zeros p (s b) (r b)
      convert polyWeighted_mul hl hr using 1 <;> dsimp [A,s,l,r,cutZeroCount,stripZeroFactors] <;> ring
    have hZ₁ : PolyWeighted p Z 0 1 := polyWeighted_linear_int_slope _ _ zero_le_one
    have hN : PolyWeighted p (C (normalization n)) β 1 := polyWeighted_C (Or.inr le_rfl)
    have hh := polyWeighted_mul (polyWeighted_mul hN hZ₁) W
    simpa only [add_zero, add_sub_assoc] using hh
  · have W : PolyWeighted p (∏ b : Fin 5, A b) 0 0 := by
      simpa only [Finset.sum_const_zero] using
        (polyWeighted_prod (p := p) Finset.univ A (fun _ => 0) 0 (fun b _ => by
          obtain ⟨_,_,hl⟩ := strip_linear_exact_zeros p (s b) (l b)
          obtain ⟨_,_,hr⟩ := strip_linear_exact_zeros p (s b) (r b)
          simpa only [A, stripZeroFactors, zero_add] using polyWeighted_mul hl hr))
    have hZ₀ : PolyWeighted p Z 0 0 := polyWeighted_linear_int_slope _ _ le_rfl
    have hN : PolyWeighted p (C (normalization n)) β 0 := polyWeighted_C (Or.inr le_rfl)
    simpa only [add_zero] using polyWeighted_mul (polyWeighted_mul hN hZ₀) W

end OddZetaFour.G46.Arithmetic
