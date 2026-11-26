import OddZetaFour.G46.Arithmetic.FoldedFactorization

/-! Valuation estimates for monic remainder in a translated folded variable. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem weighted_X_pow (p : ℕ) [Fact p.Prime] (d : ℕ) (slope : ℤ) :
    PolyWeighted p ((X : ℚ[X]) ^ d) (slope * (d : ℤ)) slope := by
  intro j
  rw [coeff_X_pow]
  split_ifs with h
  · subst j
    simpa using valAtLeast_one p
  · exact valAtLeast_zero p _

/-- Monic long division preserves a coefficient floor with linear slope if
the divisor's leading term has weight equal to its degree times the slope. -/
theorem polyWeighted_modByMonic (p : ℕ) [Fact p.Prime] (A B : ℚ[X])
    (hB : B.Monic) (floor slope : ℤ) (hA : PolyWeighted p A floor slope)
    (hw : PolyWeighted p B (slope * (B.natDegree : ℤ)) slope) :
    PolyWeighted p (A %ₘ B) floor slope := by
  classical
  revert hA
  refine (Polynomial.degree_lt_wf (R := ℚ)).induction (C := fun P => PolyWeighted p P floor slope → PolyWeighted p (P %ₘ B) floor slope) A ?_
  intro A ih hA
  by_cases hzero : A = 0
  · subst A
    rw [zero_modByMonic]
    exact hA
  by_cases hdeg : A.degree < B.degree
  · rw [(modByMonic_eq_self_iff hB).mpr hdeg]
    exact hA
  have hge : B.degree ≤ A.degree := le_of_not_gt hdeg
  have hn : B.natDegree ≤ A.natDegree := by
    simpa only [degree_eq_natDegree hzero, degree_eq_natDegree hB.ne_zero, Nat.cast_le] using hge
  let d := A.natDegree - B.natDegree
  let Q : ℚ[X] := C A.leadingCoeff * X ^ d
  let T := A - B * Q
  have hT : T.degree < A.degree := div_wf_lemma ⟨hge, hzero⟩ hB
  have hL : ValAtLeast p (floor - slope * (A.natDegree : ℤ)) A.leadingCoeff := hA A.natDegree
  have hQ : PolyWeighted p Q (floor - slope * (B.natDegree : ℤ)) slope := by
    have he : floor - slope * (A.natDegree : ℤ) + slope * (d : ℤ) =
        floor - slope * (B.natDegree : ℤ) := by
      dsimp only [d]
      rw [Nat.cast_sub hn]
      ring
    simpa only [Q, he] using polyWeighted_mul (polyWeighted_C hL) (weighted_X_pow p d slope)
  have hBQ : PolyWeighted p (B * Q) floor slope := by
    simpa only [add_sub_cancel] using polyWeighted_mul hw hQ
  have hwT : PolyWeighted p T floor slope := by
    intro j
    rw [show T = A - B * Q by rfl, coeff_sub]
    exact valAtLeast_sub (hA j) (hBQ j)
  have hdv : B ∣ A - T := by
    rw [show A - T = B * Q by dsimp only [T]; ring]
    exact dvd_mul_right _ _
  rw [modByMonic_eq_of_dvd_sub hB hdv]
  exact ih T hT hwT

/-- Compute the remainder before or after translating its variable. -/
theorem taylor_modByMonic_eq (x : ℚ) (A B : ℚ[X]) (hB : B.Monic) :
    taylor x (A %ₘ B) = taylor x A %ₘ taylor x B := by
  have ht : (taylor x B).Monic := by
    rw [Monic.def, leadingCoeff_taylor]
    exact hB
  have hsmall : (taylor x (A %ₘ B)).degree < (taylor x B).degree := by
    simpa only [degree_taylor] using degree_modByMonic_lt A hB
  obtain ⟨Q, hQ⟩ := dvd_neg.mpr (dvd_modByMonic_sub A B)
  have hdv' : taylor x B ∣ taylor x (A - A %ₘ B) := by
    have he : A - A %ₘ B = B * Q := by simpa only [neg_sub] using hQ
    exact ⟨taylor x Q, by rw [he, taylor_mul]⟩
  rw [map_sub] at hdv'
  exact ((modByMonic_eq_self_iff ht).mpr hsmall).symm.trans
    (modByMonic_eq_of_dvd_sub ht hdv').symm

/-- A bounded linear valuation loss survives monic reduction in the
translated coordinate. -/
theorem valAtLeast_taylor_remainder_min (p k : ℕ) [Fact p.Prime] (x : ℚ)
    (A B : ℚ[X]) (hB : B.Monic)
    (hA : ∀ a : ℕ, ValAtLeast p (-min (a : ℤ) (k : ℤ)) ((taylor x A).coeff a))
    (hw : PolyWeighted p (taylor x B) (B.natDegree : ℤ) 1) (a : ℕ) :
    ValAtLeast p (-min (a : ℤ) (k : ℤ)) ((taylor x (A %ₘ B)).coeff a) := by
  let Bt := taylor x B
  let At := taylor x A
  have ht : Bt.Monic := by
    change (taylor x B).Monic
    rw [Monic.def, leadingCoeff_taylor]
    exact hB
  have hw₁ : PolyWeighted p Bt (1 * (Bt.natDegree : ℤ)) 1 := by
    simpa only [Bt, one_mul, natDegree_taylor] using hw
  have hw₀ : PolyWeighted p Bt (0 * (Bt.natDegree : ℤ)) 0 := by
    intro j
    by_cases hj : Bt.natDegree < j
    · rw [coeff_eq_zero_of_natDegree_lt hj]
      exact valAtLeast_zero _ _
    · have h := hw₁ j
      apply valAtLeast_mono h
      simp only [zero_mul, sub_zero, one_mul]
      exact sub_nonneg.mpr (by exact_mod_cast Nat.le_of_not_gt hj)
  have ha₁ : PolyWeighted p At 0 1 := by
    intro j
    apply valAtLeast_mono (hA j)
    simp only [one_mul, zero_sub, neg_le_neg_iff]
    exact min_le_left _ _
  have ha₀ : PolyWeighted p At (-(k : ℤ)) 0 := by
    intro j
    apply valAtLeast_mono (hA j)
    simp only [zero_mul, sub_zero, neg_le_neg_iff]
    exact min_le_right _ _
  have h₁ := polyWeighted_modByMonic p At Bt ht 0 1 ha₁ hw₁ a
  have h₀ := polyWeighted_modByMonic p At Bt ht (-(k : ℤ)) 0 ha₀ hw₀ a
  rw [taylor_modByMonic_eq x A B hB]
  have hz := valAtLeast_max h₁ h₀
  have he : max (-(a : ℤ)) (-(k : ℤ)) = -min (a : ℤ) (k : ℤ) := by
    rcases le_total a k with h | h
    · rw [min_eq_left (by exact_mod_cast h), max_eq_left (by omega)]
    · rw [min_eq_right (by exact_mod_cast h), max_eq_right (by omega)]
  simpa only [one_mul, zero_sub, zero_mul, sub_zero, he] using hz

end OddZetaFour.G46.Arithmetic

