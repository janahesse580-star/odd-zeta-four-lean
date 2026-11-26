import OddZetaFour.G46.Model
import OddZetaSix.B40a.PolynomialModel

noncomputable section
open Polynomial OddZetaSix
open scoped BigOperators

namespace OddZetaFour.G46

abbrev FourPolynomial := MvPolynomial (Fin 4) ℚ

def poleList (n : ℕ) : List ℕ := (List.ofFn offsets).flatMap fun d =>
  (List.range ((46-2*d)*n+1)).map fun j => (18+d)*n+1+j

def poleOrder (n k : ℕ) : ℕ := (poleList n).count k

def regularDenominator (n k : ℕ) : ℚ[X] :=
  ((poleList n).filter (· ≠ k) |>.map (fun (t : ℕ) => X+C (t : ℚ))).prod

/-- The Taylor coefficients of A/D at the new origin, with recurrence from A = DQ. -/
def localQuotient (A D : ℚ[X]) (r : ℕ) : ℚ :=
  (A.coeff r - ∑ i : Fin r, D.coeff (r-i.val)*localQuotient A D i.val) / D.coeff 0
termination_by r
decreasing_by exact i.isLt

def localPrincipal (n k ℓ : ℕ) (f g : ℚ[X]) : ℚ :=
  localQuotient
    (taylor (-(k : ℚ)) (C (normalization n) * numerator n *
      (f*g).comp (X+C (center n : ℚ))))
    (taylor (-(k : ℚ)) (regularDenominator n k)) (poleOrder n k-ℓ)

def lowerHarmonic (s m : ℕ) : ℚ :=
  ∑ b ∈ Finset.Icc 1 m, 1/(b : ℚ)^s

def zetaSymbol (ℓ : ℕ) : FourPolynomial :=
  ∑ a : Fin 4, if ℓ=3+2*a.val then MvPolynomial.X a else 0

def fourEntry (n : ℕ) (f g : ℚ[X]) : FourPolynomial :=
  ∑ k ∈ (poleList n).toFinset, ∑ ℓ ∈ Finset.Icc 1 (poleOrder n k),
    MvPolynomial.C ((ℓ+3).choose 4 * localPrincipal n k ℓ f g) *
      (zetaSymbol ℓ - MvPolynomial.C (lowerHarmonic (ℓ+4) (k-10*n-1)))

def Hpoly (n : ℕ) : Matrix (Fin (fourRank n)) (Fin (fourRank n)) FourPolynomial :=
  fun i j => fourEntry n (evenBasis i) (evenBasis j)

def Hpow (n : ℕ) : Matrix (Fin (fourRank n)) (Fin (fourRank n)) FourPolynomial :=
  fun i j => fourEntry n (X^(2*i.val)) (X^(2*j.val))

theorem symbol_degree (ℓ : ℕ) : (zetaSymbol ℓ).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  split_ifs <;> simp

theorem entry_degree (n : ℕ) (f g : ℚ[X]) : (fourEntry n f g).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  apply MvPolynomial.totalDegree_finsetSum_le
  intro ℓ hℓ
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C,zero_add]
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (symbol_degree ℓ) (by simp))

theorem Hpoly_degree (n : ℕ) : (Hpoly n).det.totalDegree ≤ fourRank n := by
  classical
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have hs : ((Equiv.Perm.sign σ : ℤ) : FourPolynomial).totalDegree = 0 := by
    change (MvPolynomial.C (Equiv.Perm.sign σ : ℚ)).totalDegree = 0
    exact MvPolynomial.totalDegree_C _
  rw [hs,zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    ∑ i : Fin (fourRank n), (Hpoly n (σ i) i).totalDegree ≤ ∑ _ : Fin (fourRank n), 1 :=
      Finset.sum_le_sum (fun i _ => entry_degree n _ _)
    _ = fourRank n := by simp

def content (n : ℕ) : ℚ :=
  if h : (Hpoly n).det = 0 then 1 else
    Classical.choose (OddZetaSix.B40a.exists_content_normalization (Hpoly n).det h)

def primitive (n : ℕ) : MvPolynomial (Fin 4) ℤ :=
  if h : (Hpoly n).det = 0 then 0 else
    Classical.choose (Classical.choose_spec (OddZetaSix.B40a.exists_content_normalization (Hpoly n).det h)).2

theorem content_ne_zero (n : ℕ) : content n ≠ 0 := by
  unfold content
  split_ifs with h
  · exact one_ne_zero
  · exact (Classical.choose_spec (OddZetaSix.B40a.exists_content_normalization (Hpoly n).det h)).1

theorem primitive_det_eq (n : ℕ) : (Hpoly n).det =
    MvPolynomial.C (content n) * (primitive n).map (Int.castRingHom ℚ) := by
  unfold content primitive
  split_ifs with h
  · simp [h]
  · exact (Classical.choose_spec
      (Classical.choose_spec (OddZetaSix.B40a.exists_content_normalization (Hpoly n).det h)).2).2.2.1

theorem primitive_degree (n : ℕ) : (primitive n).totalDegree ≤ fourRank n := by
  rw [normalized_integral_totalDegree _ _ _ (content_ne_zero n) (primitive_det_eq n)]
  exact Hpoly_degree n

theorem primitive_eval_formal (n : ℕ) :
    (content n : ℝ) * (primitive n).eval₂ (Int.castRingHom ℝ) fourValues =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) fourValues (Hpoly n).det := by
  have hring : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
    RingHom.ext fun z => by simp
  rw [primitive_det_eq n, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_map, hring]
  rfl


private theorem ratMap_eq : algebraMap ℚ ℝ = Rat.castHom ℝ := RingHom.ext_rat _ _

/-- Entry evaluation against arbitrary coordinates in the affine model.
The comparison with the fourth-derivative moment uses the analytic identity. -/
theorem fourEntry_eval (n : ℕ) (f g : ℚ[X]) (x : Fin 4 → ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (fourEntry n f g) =
      ∑ k ∈ (poleList n).toFinset, ∑ ℓ ∈ Finset.Icc 1 (poleOrder n k),
        (((ℓ+3).choose 4 * localPrincipal n k ℓ f g : ℚ) : ℝ) *
          ((∑ i : Fin 4, if ℓ = 3 + 2 * i.val then x i else 0) -
            (lowerHarmonic (ℓ+4) (k-10*n-1) : ℝ)) := by
  change (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x) (fourEntry n f g) = _
  unfold fourEntry zetaSymbol
  simp only [map_sum, map_mul, map_sub, MvPolynomial.eval₂Hom_C]
  simp only [apply_ite, map_zero, MvPolynomial.eval₂Hom_X', ratMap_eq, Rat.coe_castHom, Rat.cast_mul]

/-- Specialization commutes with the determinant of the concrete polynomial
matrix. An entrywise evaluation theorem can supply the analytic matrix. -/
theorem Hpoly_det_eval_of_entries (n : ℕ) (x : Fin 4 → ℝ)
    (M : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℝ)
    (h : ∀ i j, MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (Hpoly n i j) = M i j) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (Hpoly n).det = M.det := by
  change (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x) (Hpoly n).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact h i j

end OddZetaFour.G46


