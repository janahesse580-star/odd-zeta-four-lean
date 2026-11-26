import OddZetaFour.G46.Padic.Stage2B.IsolatedNormalized
import OddZetaSix.SixTaylor

/-! Factor counts behind the weighted Taylor bounds for the frozen ladder kernel. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

/-- The number of linear factors whose constant coefficients are divisible by p. -/
def aliasCount {ι : Type*} (p : ℕ) (s : Finset ι) (c : ι → ℤ) : ℕ :=
  (s.filter (fun i => (p : ℤ) ∣ c i)).card

theorem linear_product_weighted {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (c : ι → ℤ) :
    PolyWeighted p (∏ i ∈ s, (X+C (c i : ℚ))) (aliasCount p s c : ℤ) 1 := by
  classical
  have h := polyWeighted_prod (p := p) s (fun i => X+C (c i : ℚ))
    (fun i => if (p : ℤ) ∣ c i then (1 : ℤ) else 0) 1
    (fun i _ => polyWeighted_linear_int (c i))
  have he : (aliasCount p s c : ℤ) = ∑ i ∈ s, if (p : ℤ) ∣ c i then (1 : ℤ) else 0 := by
    simp [aliasCount]
  rwa [← he] at h

theorem linear_product_integral {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (c : ι → ℤ) :
    PolyWeighted p (∏ i ∈ s, (X+C (c i : ℚ))) 0 0 := by
  simpa only [Finset.sum_const_zero] using
    (polyWeighted_prod (p := p) s (fun i => X+C (c i : ℚ)) (fun _ => 0) 0
      (fun i _ => polyWeighted_linear_int_slope (c i) 0 le_rfl))

/-- Exact zeros can be removed without changing the alias count of
the remaining factors except by their own contribution. -/
theorem strip_linear_exact_zeros {ι : Type*} (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (c : ι → ℤ) :
    let e := (s.filter (fun i => c i = 0)).card
    let A := ∏ i ∈ s.filter (fun i => c i ≠ 0), (X+C (c i : ℚ))
    (∏ i ∈ s, (X+C (c i : ℚ))) = X^e*A ∧
      PolyWeighted p A ((aliasCount p s c : ℤ)-(e : ℤ)) 1 ∧ PolyWeighted p A 0 0 := by
  classical
  dsimp only
  have hzero : (∏ i ∈ s.filter (fun i => c i = 0), (X+C (c i : ℚ))) =
      (X : ℚ[X])^(s.filter (fun i => c i = 0)).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    simp [(mem_filter.mp hi).2]
  have he := Finset.prod_filter_mul_prod_filter_not s (fun i => c i = 0)
    (fun i => X+C (c i : ℚ))
  have hc := Finset.card_filter_add_card_filter_not
    (s := s.filter (fun i => (p : ℤ) ∣ c i)) (fun i => c i = 0)
  have hZ : (s.filter (fun i => (p : ℤ) ∣ c i)).filter (fun i => c i = 0) =
      s.filter (fun i => c i = 0) := by
    ext i
    simp only [mem_filter, and_assoc]
    exact and_congr_right (fun _ => ⟨fun h => h.2, fun h => ⟨by simp [h],h⟩⟩)
  have hN : (s.filter (fun i => (p : ℤ) ∣ c i)).filter (fun i => ¬c i = 0) =
      (s.filter (fun i => c i ≠ 0)).filter (fun i => (p : ℤ) ∣ c i) := by
    ext i
    simp only [mem_filter, and_assoc]
    tauto
  rw [hZ, hN] at hc
  have hc' : (aliasCount p (s.filter (fun i => c i ≠ 0)) c : ℤ) =
      (aliasCount p s c : ℤ)-((s.filter (fun i => c i = 0)).card : ℤ) := by
    unfold aliasCount
    omega
  refine ⟨?_, ?_, linear_product_integral p _ c⟩
  · rw [hzero] at he
    exact he.symm
  · rw [← hc']
    exact linear_product_weighted p _ c

theorem taylor_rising_int (a t : ℤ) (m : ℕ) :
    taylor (t : ℚ) (rising (a : ℚ) m) =
      ∏ j ∈ range m, (X+C (((a+(j : ℤ)+t : ℤ)) : ℚ)) := by
  unfold rising
  rw [show taylor (t : ℚ) (∏ j ∈ range m, (X+C ((a : ℚ)+(j : ℚ)))) =
    ∏ j ∈ range m, taylor (t : ℚ) (X+C ((a : ℚ)+(j : ℚ))) from
      map_prod (taylorAlgHom (t : ℚ)) _ _]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_add, taylor_X, taylor_C, add_assoc, ← C_add]
  congr 2
  push_cast
  ring

/-- The shifted starts of the ten numerator blocks, before adding
the running index of a factor. -/
def leftStartAddress (n : ℕ) (b : Fin 5) : ℤ := zeroStart b*(n : ℤ)+1

def rightStartAddress (n : ℕ) (b : Fin 5) : ℤ := 2*(center n : ℤ)-(zeroEnd b : ℤ)*n

def leftFactorConstant (n : ℕ) (b : Fin 5) (t : ℤ) (j : ℕ) : ℤ :=
  leftStartAddress n b+j+t

def rightFactorConstant (n : ℕ) (b : Fin 5) (t : ℤ) (j : ℕ) : ℤ :=
  rightStartAddress n b+j+t

/-- Numerator aliases from the two arms. The central linear factor is
integral and need not contribute to this lower bound. -/
def numeratorAliasCount (n p : ℕ) (t : ℤ) : ℕ :=
  ∑ b : Fin 5, (aliasCount p (range (zeroLength b*n)) (leftFactorConstant n b t) +
    aliasCount p (range (zeroLength b*n)) (rightFactorConstant n b t))

theorem leftBlockTaylor (n : ℕ) (b : Fin 5) (t : ℤ) :
    taylor (t : ℚ) (leftZeroBlock n b) =
      ∏ j ∈ range (zeroLength b*n), (X+C (leftFactorConstant n b t j : ℚ)) := by
  have h : ((leftStartAddress n b : ℤ) : ℚ) = (zeroStart b : ℚ)*n+1 := by
    simp [leftStartAddress]
  unfold leftZeroBlock
  rw [← h, taylor_rising_int]
  rfl

theorem rightBlockTaylor (n : ℕ) (b : Fin 5) (t : ℤ) :
    taylor (t : ℚ) (rightZeroBlock n b) =
      ∏ j ∈ range (zeroLength b*n), (X+C (rightFactorConstant n b t j : ℚ)) := by
  have h : ((rightStartAddress n b : ℤ) : ℚ) = 2*(center n : ℚ)-(zeroEnd b : ℚ)*n := by
    simp [rightStartAddress]
  unfold rightZeroBlock
  rw [← h, taylor_rising_int]
  rfl

theorem shifted_kernel_numerator_weighted (n p : ℕ) [Fact p.Prime] (t : ℤ) :
    let β := padicValRat p (normalization n)
    let A := taylor (t : ℚ) (C (normalization n)*numerator n)
    PolyWeighted p A β 0 ∧ PolyWeighted p A (β+(numeratorAliasCount n p t : ℤ)) 1 := by
  let β := padicValRat p (normalization n)
  let arm := fun b : Fin 5 => taylor (t : ℚ) (leftZeroBlock n b) *
    taylor (t : ℚ) (rightZeroBlock n b)
  let centerFactor : ℚ[X] := X+C (((t+(center n : ℤ)) : ℤ) : ℚ)
  have hcentral : taylor (t : ℚ) (X+C (center n : ℚ)) = centerFactor := by
    rw [map_add, taylor_X, taylor_C, add_assoc, ← C_add]
    simp [centerFactor]
  have hA : taylor (t : ℚ) (C (normalization n)*numerator n) =
      C (normalization n)*(centerFactor*(∏ b : Fin 5, arm b)) := by
    rw [taylor_mul, taylor_C, numerator, taylor_mul, hcentral]
    congr 1
    congr 1
    rw [show taylor (t : ℚ) (∏ b : Fin 5, leftZeroBlock n b * rightZeroBlock n b) =
      ∏ b : Fin 5, taylor (t : ℚ) (leftZeroBlock n b * rightZeroBlock n b) from
        map_prod (taylorAlgHom (t : ℚ)) _ _]
    simp only [taylor_mul, arm]
  dsimp only
  rw [hA]
  have hβ : ValAtLeast p β (normalization n) := Or.inr le_rfl
  have hcenter (slope : ℤ) (hs : 0 ≤ slope) : PolyWeighted p centerFactor 0 slope :=
    polyWeighted_linear_int_slope _ _ hs
  constructor
  · have har : PolyWeighted p (∏ b : Fin 5, arm b) 0 0 := by
      simpa only [Finset.sum_const_zero] using
        (polyWeighted_prod (p := p) Finset.univ arm (fun _ => 0) 0 (fun b _ => by
          dsimp [arm]
          rw [leftBlockTaylor, rightBlockTaylor]
          simpa only [zero_add] using polyWeighted_mul
            (linear_product_integral p _ (leftFactorConstant n b t))
            (linear_product_integral p _ (rightFactorConstant n b t))))
    simpa only [zero_add, add_zero] using polyWeighted_mul (polyWeighted_C hβ)
      (polyWeighted_mul (hcenter 0 le_rfl) har)
  · have har : PolyWeighted p (∏ b : Fin 5, arm b) (numeratorAliasCount n p t : ℤ) 1 := by
      unfold numeratorAliasCount
      push_cast
      apply polyWeighted_prod
      intro b _
      dsimp [arm]
      rw [leftBlockTaylor, rightBlockTaylor]
      exact polyWeighted_mul (linear_product_weighted p _ (leftFactorConstant n b t))
        (linear_product_weighted p _ (rightFactorConstant n b t))
    simpa only [zero_add] using polyWeighted_mul (polyWeighted_C hβ)
      (polyWeighted_mul (hcenter 1 zero_le_one) har)

end OddZetaFour.G46.Arithmetic
