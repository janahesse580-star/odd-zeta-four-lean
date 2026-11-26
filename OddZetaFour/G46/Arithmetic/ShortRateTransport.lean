import OddZetaFour.G46.Arithmetic.ShortRoomProfile

/-! The affine rate in the frozen certificate is the normalized actual
integer numerator at every interior frequency. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate Finset

private theorem shortRow_valid (r : ShortRow) (hr : r ∈ shortRows) :
    validInterval r.a r.b = true :=
  (short_check_sound (List.all_eq_true.mp shortWindow_checked r hr)).1

private theorem shortRow_left_pos (r : ShortRow) (hr : r ∈ shortRows) :
    0 < r.a.num := by
  have h := List.all_eq_true.mp shortWindow_checked r hr
  unfold checkShortRow at h
  dsimp only at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : 25*r.a.den ≤ r.a.num := h.1.1.1.1.1.2
  have hd := (validInterval_sound (shortRow_valid r hr)).1
  omega

private def blendedP (r : ShortRow) (i j : ℕ) : ℤ :=
  (4*(i*(r.a.num*r.b.den)+j*(r.b.num*r.a.den)) : ℕ)

private def blendedD (r : ShortRow) (i j : ℕ) : ℤ :=
  (4*(i+j)*r.a.den*r.b.den : ℕ)

private theorem blended_ratio (r : ShortRow) (hr : r ∈ shortRows)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (blendedP r i j : ℝ)/(blendedD r i j : ℝ) =
      ((i : ℝ)*endpoint r.a+j*endpoint r.b)/(i+j) := by
  obtain ⟨ha,hb,_⟩ := validInterval_sound (shortRow_valid r hr)
  have ha' : (r.a.den : ℝ) ≠ 0 := by positivity
  have hb' : (r.b.den : ℝ) ≠ 0 := by positivity
  have hij : (i : ℝ)+j ≠ 0 := by positivity
  unfold blendedP blendedD endpoint
  push_cast
  field_simp [ha',hb',hij]

private def blendedGrid (r : ShortRow) (hr : r ∈ shortRows)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : ShortRoomGrid r.a r.b where
  p := blendedP r i j
  D := blendedD r i j
  hp := by
    have ha := shortRow_left_pos r hr
    have hb := (validInterval_sound (shortRow_valid r hr)).2.1
    unfold blendedP
    positivity
  hD := by
    obtain ⟨ha,hb,_⟩ := validInterval_sound (shortRow_valid r hr)
    unfold blendedD
    positivity
  p4 := by
    unfold blendedP
    push_cast
    exact dvd_mul_right _ _
  D4 := by
    unfold blendedD
    push_cast
    simp only [mul_assoc]
    exact dvd_mul_right _ _
  freq := by
    rw [blended_ratio r hr i j hi hj]
    have hab := (validInterval_sound (shortRow_valid r hr)).2.2
    have h : 0 < (i : ℝ)+j := by positivity
    constructor
    · apply (lt_div_iff₀ h).mpr
      linarith only [mul_lt_mul_of_pos_left hab (show (0 : ℝ) < j by positivity)]
    · apply (div_lt_iff₀ h).mpr
      linarith only [mul_lt_mul_of_pos_left hab (show (0 : ℝ) < i by positivity)]

private theorem blended_mid_parts (r : ShortRow) :
    (blendedP r 1 1,blendedD r 1 1) = midpointParts r.a r.b := by
  simp only [blendedP,blendedD,midpointParts,one_mul]

private theorem blended_quarter_parts (r : ShortRow) :
    (blendedP r 3 1,blendedP r 1 3) = shortQuarterPoints r ∧
    blendedD r 3 1 = 2*(midpointParts r.a r.b).2 ∧
    blendedD r 1 3 = 2*(midpointParts r.a r.b).2 := by
  simp only [blendedP,blendedD,shortQuarterPoints,midpointParts,one_mul,Nat.cast_mul]
  norm_num
  ring

private theorem blended_mid_ratio (r : ShortRow) (hr : r ∈ shortRows) :
    (blendedP r 1 1 : ℝ)/(blendedD r 1 1 : ℝ) =
      (endpoint r.a+endpoint r.b)/2 := by
  rw [blended_ratio r hr 1 1 (by decide) (by decide)]
  norm_num

private theorem blended_quarter_ratio (r : ShortRow) (hr : r ∈ shortRows) :
    (blendedP r 1 3 : ℝ)/(blendedD r 1 3 : ℝ) -
    (blendedP r 3 1 : ℝ)/(blendedD r 3 1 : ℝ) =
      (endpoint r.b-endpoint r.a)/2 := by
  rw [blended_ratio r hr 1 3 (by decide) (by decide),
    blended_ratio r hr 3 1 (by decide) (by decide)]
  norm_num
  ring

end OddZetaFour.G46.Arithmetic

namespace OddZetaFour.G46.Arithmetic

open Certificate

theorem shortRoomProfile_eq_shortAffineRate (r : ShortRow) (hr : r ∈ shortRows)
    (R : ShortRoomGrid r.a r.b) (P : ℝ) :
    shortRoomProfile r R P = shortAffineRate r P := by
  have hc := List.all_eq_true.mp shortRoomFrequencies_checked r hr
  obtain ⟨A,B,hab⟩ := shortRoomProfile_affine r R
  let M := blendedGrid r hr 1 1 (by decide) (by decide)
  let L := blendedGrid r hr 3 1 (by decide) (by decide)
  let U := blendedGrid r hr 1 3 (by decide) (by decide)
  let d : ℝ := ((midpointParts r.a r.b).2 : ℝ)
  let m : ℝ := (endpoint r.a+endpoint r.b)/2
  let Q (G : ShortRoomGrid r.a r.b) : ℝ := (G.p : ℝ)/(G.D : ℝ)
  have hd : 0 < d := by
    change (0 : ℝ) < ((midpointParts r.a r.b).2 : ℝ)
    exact_mod_cast midpointParts_pos (shortRow_valid r hr)
  have hw : 0 < (endpoint r.b-endpoint r.a)/2 := by
    have h := (validInterval_sound (shortRow_valid r hr)).2.2
    linarith only [h]
  have hM : Q M = m := blended_mid_ratio r hr
  have hQU : Q U-Q L = (endpoint r.b-endpoint r.a)/2 := blended_quarter_ratio r hr
  have heM := shortNumeratorAt_eq_shortRoomProfile r hc R M
  change (shortNumeratorAt r M.p M.D : ℝ) = (M.D : ℝ)*shortRoomProfile r R (Q M) at heM
  rw [hM,hab] at heM
  have hpM : M.p = (midpointParts r.a r.b).1 := congrArg Prod.fst (blended_mid_parts r)
  have hdM : M.D = (midpointParts r.a r.b).2 := congrArg Prod.snd (blended_mid_parts r)
  rw [hpM,hdM,shortNumeratorAt_midpoint] at heM
  have hmid : shortMidRate r = A*m+B := by
    unfold shortMidRate
    apply (div_eq_iff hd.ne').mpr
    convert heM using 1 <;> ring
  obtain ⟨hPQ,hD1,hD2⟩ := blended_quarter_parts r
  let p₁ := (shortQuarterPoints r).1
  let p₂ := (shortQuarterPoints r).2
  let D := 2*(midpointParts r.a r.b).2
  have hpL : L.p = p₁ := congrArg Prod.fst hPQ
  have hpU : U.p = p₂ := congrArg Prod.snd hPQ
  have hdL : L.D = D := hD1
  have hdU : U.D = D := hD2
  have heL := shortNumeratorAt_eq_shortRoomProfile r hc R L
  have heU := shortNumeratorAt_eq_shortRoomProfile r hc R U
  change (shortNumeratorAt r L.p L.D : ℝ) = (L.D : ℝ)*shortRoomProfile r R (Q L) at heL
  change (shortNumeratorAt r U.p U.D : ℝ) = (U.D : ℝ)*shortRoomProfile r R (Q U) at heU
  rw [hpL,hdL,hab] at heL
  rw [hpU,hdU,hab] at heU
  have hslope : shortAffineSlope r = A := by
    unfold shortAffineSlope
    change ((shortNumeratorAt r p₂ D : ℝ)-(shortNumeratorAt r p₁ D : ℝ))/
      (((D : ℝ)*(endpoint r.b-endpoint r.a))/2) = A
    have hd' : (0 : ℝ) < D := by dsimp only [D]; push_cast; change 0 < 2*d; positivity
    have hden : (((D : ℝ)*(endpoint r.b-endpoint r.a))/2) ≠ 0 := by
      rw [mul_div_assoc]
      exact (mul_pos hd' hw).ne'
    apply (div_eq_iff hden).mpr
    rw [heL,heU]
    calc
      _ = A*(D : ℝ)*(Q U-Q L) := by ring
      _ = _ := by rw [hQU]; ring
  rw [hab,shortAffineRate,shortAffineIntercept,hslope,hmid]
  change A*P+B = A*P+(A*m+B-A*m)
  ring

theorem shortNumeratorAt_scaled_room_eq (r : ShortRow) (hr : r ∈ shortRows)
    (n p : ℕ) (hn : 0 < n)
    (hP : (p : ℝ)/(n : ℝ) ∈ Set.Ioo (endpoint r.a) (endpoint r.b)) :
    (shortNumeratorAt r (4*p) (4*n) : ℝ)/4 = (n : ℝ)*shortAffineRate r ((p : ℝ)/n) := by
  have hc := List.all_eq_true.mp shortRoomFrequencies_checked r hr
  have hpot := (room_floor_data hc hP (show 1 ∈ roomFrequencies by decide +kernel)).1
  have hp : 0 < p := by
    have hn' : (0 : ℝ) < n := by positivity
    have hpos := (lt_div_iff₀ hn').mp hpot
    exact_mod_cast (show (0 : ℝ) < p by simpa only [zero_mul] using hpos)
  have hr' : ((4*(p : ℤ) : ℤ) : ℝ)/((4*(n : ℤ) : ℤ) : ℝ) = (p : ℝ)/(n : ℝ) := by
    push_cast
    rw [mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  let G : ShortRoomGrid r.a r.b :=
    ⟨4*p,4*n,by positivity,by positivity,dvd_mul_right _ _,dvd_mul_right _ _,hr'.symm ▸ hP⟩
  have he := shortNumeratorAt_eq_shortRoomProfile r hc G G
  rw [shortRoomProfile_eq_shortAffineRate r hr] at he
  change (shortNumeratorAt r (4*p) (4*n) : ℝ) = ((4*(n : ℤ) : ℤ) : ℝ)*
    shortAffineRate r (((4*(p : ℤ) : ℤ) : ℝ)/((4*(n : ℤ) : ℤ) : ℝ)) at he
  rw [hr'] at he
  push_cast at he
  rw [he]
  ring

end OddZetaFour.G46.Arithmetic
