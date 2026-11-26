import OddZetaFour.G46.Arithmetic.PoleAliasCounts
import OddZetaFour.G46.Arithmetic.FoldedFactorization

/-! Both aliases in a folded square class see the same actual denominator
and numerator multiplicities. -/

noncomputable section

open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

open Certificate

theorem hits_congr_modEq (lo hi x y : ℤ) (p : ℕ) (hp : 0 < p) (hlo : lo ≤ hi)
    (h : x ≡ y [ZMOD (p : ℤ)]) : hits lo hi x p = hits lo hi y p := by
  rw [hits_eq_card lo hi x p hp hlo, hits_eq_card lo hi y p hp hlo]
  congr 2
  ext t
  simp only [mem_filter]
  exact and_congr_right fun _ => ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

theorem hits_reflect_interval (lo hi x : ℤ) (p : ℕ) (hp : 0 < p) (hlo : lo ≤ hi) :
    hits lo hi (-x) p = hits (-hi-1) (-lo-1) x p := by
  rw [hits_eq_card lo hi (-x) p hp hlo, hits_eq_card _ _ x p hp (by omega)]
  congr 1
  apply Finset.card_bij (fun (t : ℤ) _ => -t)
  · intro t ht
    obtain ⟨hl, hr⟩ := mem_filter.mp ht
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hl
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa using hr.neg
  · intro t _ u _ h
    omega
  · intro t ht
    obtain ⟨hl,hr⟩ := mem_filter.mp ht
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hl
    exact ⟨-t, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩, hr.neg⟩, neg_neg t⟩

theorem poleAliasMultiplicity_modEq (n p : ℕ) (hp : 0 < p) {x y : ℤ}
    (h : x ≡ y [ZMOD (p : ℤ)]) :
    poleAliasMultiplicity n p x = poleAliasMultiplicity n p y := by
  rw [poleAliasMultiplicity_eq_hits n p hp x,poleAliasMultiplicity_eq_hits n p hp y]
  exact sum_congr rfl fun b _ => hits_congr_modEq _ _ _ _ p hp (by omega) h

theorem poleAliasMultiplicity_neg (n p : ℕ) (hp : 0 < p) (x : ℤ) :
    poleAliasMultiplicity n p (-x) = poleAliasMultiplicity n p x := by
  rw [poleAliasMultiplicity_eq_hits n p hp (-x),poleAliasMultiplicity_eq_hits n p hp x]
  apply sum_congr rfl
  intro b _
  rw [hits_reflect_interval _ _ x p hp (by omega)]
  congr 1
  ring

def centeredZeroAliases (n p : ℕ) (x : ℤ) : ℤ :=
  (numeratorAliasCount n p (x-center n) : ℤ)

theorem centeredZeroAliases_eq_hits (n p : ℕ) (hp : 0 < p) (x : ℤ) :
    centeredZeroAliases n p x = ∑ b : Fin 5,
      (hits (zeroRadiusLow b*n) (zeroRadiusHigh b*n) x p +
       hits (-zeroRadiusHigh b*n-1) (-zeroRadiusLow b*n-1) x p) := by
  unfold centeredZeroAliases
  rw [numeratorAliasCount_eq_hits n p hp]
  simp only [sub_add_cancel]

private theorem zeroRadius_le (b : Fin 5) : zeroRadiusLow b ≤ zeroRadiusHigh b := by
  have h := zeroLength_eq_radii b
  omega

theorem centeredZeroAliases_modEq (n p : ℕ) (hp : 0 < p) {x y : ℤ}
    (h : x ≡ y [ZMOD (p : ℤ)]) : centeredZeroAliases n p x = centeredZeroAliases n p y := by
  rw [centeredZeroAliases_eq_hits n p hp x,centeredZeroAliases_eq_hits n p hp y]
  apply sum_congr rfl
  intro b _
  have hl := mul_le_mul_of_nonneg_right (zeroRadius_le b) (Nat.cast_nonneg n)
  rw [hits_congr_modEq _ _ _ _ p hp hl h, hits_congr_modEq _ _ _ _ p hp (by linarith) h]

theorem centeredZeroAliases_neg (n p : ℕ) (hp : 0 < p) (x : ℤ) :
    centeredZeroAliases n p (-x) = centeredZeroAliases n p x := by
  rw [centeredZeroAliases_eq_hits n p hp (-x),centeredZeroAliases_eq_hits n p hp x]
  apply sum_congr rfl
  intro b _
  have h := mul_le_mul_of_nonneg_right (zeroRadius_le b) (Nat.cast_nonneg n)
  rw [hits_reflect_interval _ _ x p hp h, hits_reflect_interval _ _ x p hp (by linarith)]
  have he₁ : -(zeroRadiusHigh b*(n : ℤ))-1 = -zeroRadiusHigh b*n-1 := by ring
  have he₂ : -(zeroRadiusLow b*(n : ℤ))-1 = -zeroRadiusLow b*n-1 := by ring
  rw [he₁,he₂,show -(-zeroRadiusLow b*(n : ℤ)-1)-1 = zeroRadiusLow b*n by ring,
    show -(-zeroRadiusHigh b*(n : ℤ)-1)-1 = zeroRadiusHigh b*n by ring, add_comm]

theorem poleFiber_centered_congruence (n p k : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (h : k ∈ poleFiber n p hp r) :
    ((center n : ℤ)-k ≡ (r.val : ℤ) [ZMOD (p : ℤ)]) ∨
      ((center n : ℤ)-k ≡ -(r.val : ℤ) [ZMOD (p : ℤ)]) := by
  have hr := (mem_filter.mp h).2
  have hx := foldMod_congruence p hp ((center n : ℤ)-k)
  change foldMod p hp ((center n : ℤ)-k) = r at hr
  rw [hr] at hx
  have he := Int.modEq_iff_dvd.mpr hx
  unfold foldSign at he
  split_ifs at he
  · exact Or.inl (by simpa using he.symm)
  · exact Or.inr (by simpa using he.neg.symm)

theorem poleFiber_square_congruence (n p k : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (h : k ∈ poleFiber n p hp r) :
    (p : ℤ) ∣ ((center n : ℤ)-k)^2-(r.val : ℤ)^2 := by
  rcases poleFiber_centered_congruence n p k hp r h with h | h
  · exact Int.modEq_iff_dvd.mp ((Int.ModEq.pow 2 h).symm)
  · simpa using Int.modEq_iff_dvd.mp ((Int.ModEq.pow 2 h).symm)

theorem poleFiber_alias_counts (n p k : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (h : k ∈ poleFiber n p hp r) :
    cofactorAliasMultiplicity n p k+(poleOrder n k : ℤ) = poleAliasMultiplicity n p r.val ∧
      (numeratorAliasCount n p (-(k : ℤ)) : ℤ) = centeredZeroAliases n p r.val := by
  have hZ : (numeratorAliasCount n p (-(k : ℤ)) : ℤ) =
      centeredZeroAliases n p ((center n : ℤ)-k) := by
    unfold centeredZeroAliases
    rw [show (center n : ℤ)-k-center n = -(k : ℤ) by ring]
  rw [cofactorAliasMultiplicity_add_order_eq_poleAlias n p k (mem_filter.mp h).1,hZ]
  rcases poleFiber_centered_congruence n p k hp r h with h | h
  · exact ⟨poleAliasMultiplicity_modEq n p hp h,centeredZeroAliases_modEq n p hp h⟩
  · exact ⟨(poleAliasMultiplicity_modEq n p hp h).trans (poleAliasMultiplicity_neg n p hp _),
      (centeredZeroAliases_modEq n p hp h).trans (centeredZeroAliases_neg n p hp _)⟩

end OddZetaFour.G46.Arithmetic

