import OddZetaFour.G46.Certificate.Analytic.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Real semantics of the fixed-point operations used by the G46 certificate. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic

def Encloses (b : Bounds) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ (unit : ℝ)*x ∧ (unit : ℝ)*x ≤ (b.hi : ℝ)

theorem unit_pos : (0 : ℝ) < unit := by norm_num [unit]
theorem unit_pos_int : 0 < unit := by norm_num [unit]

theorem int_floor_le_div (a d : ℤ) (hd : 0 < d) :
    (a/d : ℤ) ≤ (a : ℝ)/(d : ℝ) := by
  rw [le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)]
  exact_mod_cast Int.ediv_mul_le a hd.ne'

theorem int_div_le_ceil (a d : ℤ) (hd : 0 < d) :
    (a : ℝ)/(d : ℝ) ≤ (ceilDiv a d : ℝ) := by
  have h := int_floor_le_div (-a) d hd
  rw [Int.cast_neg, neg_div] at h
  unfold ceilDiv
  push_cast
  linarith

theorem encloses_point (a : ℤ) :
    Encloses (Bounds.point a) ((a : ℝ)/(unit : ℝ)) := by
  unfold Encloses Bounds.point
  have he : (unit : ℝ)*((a : ℝ)/(unit : ℝ)) = a := by
    field_simp [unit_pos.ne']
  rw [he]
  exact ⟨le_rfl,le_rfl⟩

theorem encloses_ofRatio (a d : ℤ) (hd : 0 < d) :
    Encloses (Bounds.ofRatio a d) ((a : ℝ)/d) := by
  unfold Encloses Bounds.ofRatio
  rw [← mul_div_assoc, mul_comm (unit : ℝ)]
  exact ⟨by simpa only [Int.cast_mul] using int_floor_le_div (a*unit) d hd,
    by simpa only [Int.cast_mul] using int_div_le_ceil (a*unit) d hd⟩

theorem encloses_ofRat (q : ℚ) :
    Encloses (Bounds.ofRat q) (q : ℝ) := by
  have h := encloses_ofRatio q.num q.den (by exact_mod_cast q.den_pos)
  have hq : (q.num : ℝ)/(q.den : ℝ) = (q : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using
      congrArg (fun t : ℚ => (t : ℝ)) (Rat.num_div_den q)
  simpa only [Bounds.ofRat,Int.cast_natCast,hq] using h

theorem encloses_ofInt (a : ℤ) :
    Encloses (Bounds.ofInt a) (a : ℝ) := by
  unfold Encloses Bounds.ofInt Bounds.point
  simp only [Int.cast_mul]
  rw [mul_comm (unit : ℝ)]
  exact ⟨le_rfl,le_rfl⟩

theorem Encloses.add {a b : Bounds} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a+b) (x+y) := by
  change ((a.lo+b.lo : ℤ) : ℝ) ≤ (unit : ℝ)*(x+y) ∧
    (unit : ℝ)*(x+y) ≤ ((a.hi+b.hi : ℤ) : ℝ)
  rw [mul_add]
  push_cast
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem Encloses.neg {a : Bounds} {x : ℝ} (ha : Encloses a x) :
    Encloses (-a) (-x) := by
  change ((-a.hi : ℤ) : ℝ) ≤ (unit : ℝ)*(-x) ∧ (unit : ℝ)*(-x) ≤ ((-a.lo : ℤ) : ℝ)
  simp only [Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

theorem Encloses.sub {a b : Bounds} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a-b) (x-y) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Encloses.scale {a : Bounds} {x : ℝ} (ha : Encloses a x) (k : ℤ) :
    Encloses (a.scale k) (x*(k : ℝ)) := by
  unfold Bounds.scale Encloses
  rw [←mul_assoc]
  split_ifs with h
  · have hk : (k : ℝ) ≤ 0 := by exact_mod_cast h.le
    push_cast
    exact ⟨mul_le_mul_of_nonpos_right ha.2 hk,mul_le_mul_of_nonpos_right ha.1 hk⟩
  · have hk : (0 : ℝ) ≤ k := by exact_mod_cast le_of_not_gt h
    push_cast
    exact ⟨mul_le_mul_of_nonneg_right ha.1 hk,mul_le_mul_of_nonneg_right ha.2 hk⟩

theorem Encloses.divInt {a : Bounds} {x : ℝ} (ha : Encloses a x) {d : ℤ} (hd : 0 < d) :
    Encloses (a.divInt d) (x/(d : ℝ)) := by
  have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd.le
  unfold Bounds.divInt Encloses
  rw [←mul_div_assoc]
  exact ⟨(int_floor_le_div _ _ hd).trans (div_le_div_of_nonneg_right ha.1 hdR),
    (div_le_div_of_nonneg_right ha.2 hdR).trans (int_div_le_ceil _ _ hd)⟩

private theorem product_lower {a b c d x y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y := by
  by_cases hy : 0 ≤ y
  · refine (min_le_left _ _).trans ?_
    apply le_trans ?_ (mul_le_mul_of_nonneg_right ha hy)
    by_cases h : 0 ≤ a
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hc h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hd (le_of_not_ge h))
  · refine (min_le_right _ _).trans ?_
    apply le_trans ?_ (mul_le_mul_of_nonpos_right hb (le_of_not_ge hy))
    by_cases h : 0 ≤ b
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hc h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hd (le_of_not_ge h))

private theorem product_upper {a b c d x y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  by_cases hy : 0 ≤ y
  · refine (mul_le_mul_of_nonneg_right hb hy).trans ((?_ : b*y ≤ max (b*c) (b*d)).trans (le_max_right _ _))
    by_cases h : 0 ≤ b
    · exact (mul_le_mul_of_nonneg_left hd h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hc (le_of_not_ge h)).trans (le_max_left _ _)
  · refine (mul_le_mul_of_nonpos_right ha (le_of_not_ge hy)).trans ((?_ : a*y ≤ max (a*c) (a*d)).trans (le_max_left _ _))
    by_cases h : 0 ≤ a
    · exact (mul_le_mul_of_nonneg_left hd h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hc (le_of_not_ge h)).trans (le_max_left _ _)

theorem Encloses.mul {a b : Bounds} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a*b) (x*y) := by
  let l := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let u := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  change ((l/unit : ℤ) : ℝ) ≤ (unit : ℝ)*(x*y) ∧
    (unit : ℝ)*(x*y) ≤ (ceilDiv u unit : ℝ)
  have hl : (l : ℝ) ≤ ((unit : ℝ)*x)*((unit : ℝ)*y) := by
    simpa only [l,Int.cast_min,Int.cast_mul] using product_lower ha.1 ha.2 hb.1 hb.2
  have hu : ((unit : ℝ)*x)*((unit : ℝ)*y) ≤ (u : ℝ) := by
    simpa only [u,Int.cast_max,Int.cast_mul] using product_upper ha.1 ha.2 hb.1 hb.2
  constructor
  · apply (int_floor_le_div _ _ unit_pos_int).trans
    apply (div_le_iff₀ unit_pos).mpr
    exact hl.trans_eq (by ring)
  · refine ((le_div_iff₀ unit_pos).mpr ?_).trans (int_div_le_ceil _ _ unit_pos_int)
    exact (show ((unit : ℝ)*(x*y))*unit = ((unit : ℝ)*x)*((unit : ℝ)*y) by ring).le.trans hu

theorem Encloses.maxWith {a b : Bounds} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a.maxWith b) (max x y) := by
  unfold Encloses Bounds.maxWith
  simp only [Int.cast_max, mul_max_of_nonneg _ _ unit_pos.le]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

end OddZetaFour.G46.Analysis

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic

theorem Encloses.hull_left {a b : Bounds} {x : ℝ} (ha : Encloses a x) :
    Encloses (a.hull b) x := by
  unfold Encloses Bounds.hull
  simp only [Int.cast_min,Int.cast_max]
  exact ⟨(min_le_left _ _).trans ha.1,ha.2.trans (le_max_left _ _)⟩

theorem Encloses.square {a : Bounds} {x : ℝ} (ha : Encloses a x) :
    Encloses a.square (x^2) := by
  let L := if a.lo ≤ 0 ∧ 0 ≤ a.hi then (0 : ℤ) else min (a.lo*a.lo) (a.hi*a.hi)
  let U := max (a.lo*a.lo) (a.hi*a.hi)
  let y := (unit : ℝ)*x
  have hy₁ : (a.lo : ℝ) ≤ y := ha.1
  have hy₂ : y ≤ (a.hi : ℝ) := ha.2
  have hl : (L : ℝ) ≤ y^2 := by
    unfold L
    split_ifs with h
    · simpa using sq_nonneg y
    · rw [Int.cast_min]
      push_cast
      by_cases h₁ : 0 ≤ a.lo
      · have hl₀ : (0 : ℝ) ≤ a.lo := by exact_mod_cast h₁
        have hy₀ := hl₀.trans hy₁
        have H := mul_nonneg (sub_nonneg.mpr hy₁) (add_nonneg hy₀ hl₀)
        exact (min_le_left _ _).trans (by nlinarith only [H])
      · have h₂ : a.hi ≤ 0 := by
          have H : 0 ≤ a.lo ∨ a.hi < 0 := by omega
          exact (H.resolve_left h₁).le
        have hh₀ : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h₂
        have hy₀ := hy₂.trans hh₀
        have H := mul_nonneg (sub_nonneg.mpr hy₂) (neg_nonneg.mpr (add_nonpos hy₀ hh₀))
        exact (min_le_right _ _).trans (by nlinarith only [H])
  have hu : y^2 ≤ (U : ℝ) := by
    unfold U
    push_cast
    by_cases hy : 0 ≤ y
    · have hh := hy.trans hy₂
      have H := mul_nonneg (sub_nonneg.mpr hy₂) (add_nonneg hh hy)
      exact le_max_of_le_right (by nlinarith only [H])
    · have hh := hy₁.trans (le_of_not_ge hy)
      have H := mul_nonneg (sub_nonneg.mpr hy₁) (neg_nonneg.mpr (add_nonpos hh (le_of_not_ge hy)))
      exact le_max_of_le_left (by nlinarith only [H])
  change ((L / unit : ℤ) : ℝ) ≤ (unit : ℝ)*x^2 ∧
    (unit : ℝ)*x^2 ≤ (ceilDiv U unit : ℝ)
  constructor
  · apply (int_floor_le_div _ _ unit_pos_int).trans
    apply (div_le_iff₀ unit_pos).mpr
    exact hl.trans_eq (by dsimp only [y]; ring)
  · refine ((le_div_iff₀ unit_pos).mpr ?_).trans (int_div_le_ceil _ _ unit_pos_int)
    exact (show ((unit : ℝ)*x^2)*unit = y^2 by dsimp only [y]; ring).le.trans hu

private theorem div_endpoint_lower (v l u y : ℝ) (hl : 0 < l) (h₁ : l ≤ y) (h₂ : y ≤ u) :
    min (v/l) (v/u) ≤ v/y := by
  have hy := hl.trans_le h₁
  have hu := hy.trans_le h₂
  by_cases hv : 0 ≤ v
  · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hv hy h₂)
  · have h := div_le_div_of_nonneg_left (neg_nonneg.mpr (le_of_not_ge hv)) hl h₁
    simp only [neg_div,neg_le_neg_iff] at h
    exact (min_le_left _ _).trans h

private theorem div_endpoint_upper (v l u y : ℝ) (hl : 0 < l) (h₁ : l ≤ y) (h₂ : y ≤ u) :
    v/y ≤ max (v/l) (v/u) := by
  have hy := hl.trans_le h₁
  by_cases hv : 0 ≤ v
  · exact (div_le_div_of_nonneg_left hv hl h₁).trans (le_max_left _ _)
  · have h := div_le_div_of_nonneg_left (neg_nonneg.mpr (le_of_not_ge hv)) hy h₂
    simp only [neg_div,neg_le_neg_iff] at h
    exact h.trans (le_max_right _ _)

theorem Encloses.divPositive {a b : Bounds} {x y : ℝ}
    (ha : Encloses a x) (hb : Encloses b y) (hb₀ : 0 < b.lo) :
    Encloses (a.divPositive b) (x/y) := by
  have hbR : (0 : ℝ) < b.lo := by exact_mod_cast hb₀
  have hY : 0 < (unit : ℝ)*y := hbR.trans_le hb.1
  have hH : 0 < b.hi := by exact_mod_cast hY.trans_le hb.2
  have hy : y ≠ 0 := (mul_ne_zero_iff.mp hY.ne').2
  have he (t : ℝ) : ((unit : ℝ)*t)*unit/((unit : ℝ)*y) = (unit : ℝ)*(t/y) := by
    field_simp [unit_pos.ne',hy]
  have hlow : ((a.lo : ℝ)*unit)/((unit : ℝ)*y) ≤ (unit : ℝ)*(x/y) := by
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha.1 unit_pos.le) hY.le
    exact h.trans_eq (he x)
  have hupp : (unit : ℝ)*(x/y) ≤ ((a.hi : ℝ)*unit)/((unit : ℝ)*y) := by
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha.2 unit_pos.le) hY.le
    exact (he x).symm.le.trans h
  unfold Encloses Bounds.divPositive
  dsimp only
  simp only [Int.cast_min,Int.cast_max]
  constructor
  · refine (min_le_min (int_floor_le_div _ _ hb₀) (int_floor_le_div _ _ hH)).trans ?_
    push_cast
    exact (div_endpoint_lower _ _ _ _ hbR hb.1 hb.2).trans hlow
  · refine hupp.trans ((div_endpoint_upper _ _ _ _ hbR hb.1 hb.2).trans ?_)
    exact max_le_max (by simpa only [Int.cast_mul] using int_div_le_ceil (a.hi*unit) b.lo hb₀)
      (by simpa only [Int.cast_mul] using int_div_le_ceil (a.hi*unit) b.hi hH)

end OddZetaFour.G46.Analysis
