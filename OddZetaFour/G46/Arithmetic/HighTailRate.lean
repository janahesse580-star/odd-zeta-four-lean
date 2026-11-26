import OddZetaFour.G46.Arithmetic.ShortWindowRate
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-! Large-prime factorial layers and the integral of an affine height capped at rank. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate Finset
open scoped BigOperators Interval

/-- The affine interpolation of the endpoint heights of one open room. -/
def affineEndpoints (a b left right x : ℝ) : ℝ :=
  left + (right-left)/(b-a)*(x-a)

private theorem integral_affineEndpoints (a b l r : ℝ) (hab : a < b) :
    (∫ x in a..b, affineEndpoints a b l r x) = (b-a)*(l+r)/2 := by
  have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  calc
    _ = ∫ x in a..b, ((r-l)/(b-a))*x+(l-((r-l)/(b-a))*a) := by
      apply intervalIntegral.integral_congr
      intro x _
      unfold affineEndpoints
      ring
    _ = _ := by
      rw [integral_affine_exact]
      field_simp
      ring

private theorem affineEndpoints_mono {a b l r : ℝ} (hab : a < b) (hlr : l ≤ r) :
    Monotone (affineEndpoints a b l r) := by
  intro x y hxy
  unfold affineEndpoints
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy a)
    (div_nonneg (sub_nonneg.mpr hlr) (sub_nonneg.mpr hab.le))) _

private theorem affineEndpoints_left (a b l r : ℝ) : affineEndpoints a b l r a = l := by
  simp [affineEndpoints]

private theorem affineEndpoints_right {a b l r : ℝ} (hab : a < b) :
    affineEndpoints a b l r b = r := by
  have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  unfold affineEndpoints
  field_simp
  ring

private theorem integral_cap_affineEndpoints_of_le (a b l r cap : ℝ)
    (hab : a < b) (hlr : l ≤ r) :
    (∫ x in a..b, min cap (affineEndpoints a b l r x)) =
      (b-a) * (if l < cap ∧ cap < r then cap - (cap-l)^2/(2*(r-l))
        else (min cap l + min cap r)/2) := by
  have hm := affineEndpoints_mono hab hlr
  have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  by_cases hcL : cap ≤ l
  · rw [ite_eq_right (fun h => (not_lt_of_ge hcL) h.1),
      min_eq_left hcL, min_eq_left (hcL.trans hlr)]
    calc
      _ = ∫ _ in a..b, cap := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hxa := (Set.mem_Icc.mp (Set.uIcc_of_le hab.le ▸ hx)).1
        have he := hm hxa
        rw [affineEndpoints_left] at he
        exact min_eq_left (hcL.trans he)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  by_cases hcR : r ≤ cap
  · rw [ite_eq_right (fun h => (not_lt_of_ge hcR) h.2),
      min_eq_right (hlr.trans hcR), min_eq_right hcR]
    calc
      _ = ∫ x in a..b, affineEndpoints a b l r x := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hxb := (Set.mem_Icc.mp (Set.uIcc_of_le hab.le ▸ hx)).2
        have he := hm hxb
        rw [affineEndpoints_right hab] at he
        exact min_eq_right (he.trans hcR)
      _ = _ := by rw [integral_affineEndpoints _ _ _ _ hab]; ring
  have hl : l < cap := lt_of_not_ge hcL
  have hr : cap < r := lt_of_not_ge hcR
  have hpos : 0 < (r-l) := sub_pos.mpr (hl.trans hr)
  let c := a+(b-a)*(cap-l)/(r-l)
  have hac : a < c := by
    dsimp [c]
    have hz : 0 < (b-a)*(cap-l)/(r-l) := by positivity
    linarith
  have hcb : c < b := by
    dsimp [c]
    have hz : (b-a)*(cap-l)/(r-l) < b-a := by
      apply (div_lt_iff₀ hpos).2
      exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hab)
    linarith
  have hc : affineEndpoints a b l r c = cap := by
    dsimp [c,affineEndpoints]
    field_simp [hpos.ne']
    ring
  have hcont : Continuous (fun x => min cap (affineEndpoints a b l r x)) := by
    unfold affineEndpoints
    fun_prop
  have hleft : (∫ x in a..c, min cap (affineEndpoints a b l r x)) =
      (c-a)*(l+cap)/2 := by
    calc
      _ = ∫ x in a..c, (r-l)/(b-a)*x + (l-((r-l)/(b-a))*a) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hxc := (Set.mem_Icc.mp (Set.uIcc_of_le hac.le ▸ hx)).2
        change min cap (affineEndpoints a b l r x) = _
        rw [min_eq_right ((hm hxc).trans_eq hc)]
        unfold affineEndpoints
        ring
      _ = _ := by
        rw [integral_affine_exact]
        dsimp [c]
        field_simp [hpos.ne']
        ring
  have hright : (∫ x in c..b, min cap (affineEndpoints a b l r x)) =
      (b-c)*cap := by
    calc
      _ = ∫ _ in c..b, cap := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hcx := (Set.mem_Icc.mp (Set.uIcc_of_le hcb.le ▸ hx)).1
        exact min_eq_left (hc.symm.trans_le (hm hcx))
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a c)
    (hcont.intervalIntegrable c b), hleft, hright, ite_eq_left ⟨hl,hr⟩]
  dsimp [c]
  field_simp [hpos.ne']
  ring

/-- A clipped layer is integrated exactly, including an interior cap crossing. -/
theorem integral_cap_affineEndpoints (a b l r cap : ℝ) (hab : a < b) :
    (∫ x in a..b, min cap (affineEndpoints a b l r x)) =
      (b-a) * (if min l r < cap ∧ cap < max l r
        then cap - (cap-min l r)^2/(2*(max l r-min l r))
        else (min cap l + min cap r)/2) := by
  by_cases hlr : l ≤ r
  · rw [min_eq_left hlr,max_eq_right hlr]
    exact integral_cap_affineEndpoints_of_le _ _ _ _ _ hab hlr
  have hrl : r ≤ l := le_of_not_ge hlr
  have hrf (x : ℝ) : affineEndpoints a b l r (a+b-x) = affineEndpoints a b r l x := by
    unfold affineEndpoints
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have he : (∫ x in a..b, min cap (affineEndpoints a b r l x)) =
      ∫ x in a..b, min cap (affineEndpoints a b l r x) := by
    simp_rw [← hrf]
    simpa only [show a+b-b = a by ring,show a+b-a = b by ring]
      using (intervalIntegral.integral_comp_sub_left
        (f := fun x : ℝ => min cap (affineEndpoints a b l r x)) (a := a) (b := b) (a+b))
  rw [← he,min_eq_right hrl,max_eq_left hrl,integral_cap_affineEndpoints_of_le _ _ _ _ _ hab hrl,add_comm (min cap l)]

/-- Extrapolation from quarter points evaluates the affine layer exactly. -/
theorem affineEndpoints_quarters (a b u v x : ℝ) (hab : a < b) :
    affineEndpoints a b ((3*u-v)/2) ((3*v-u)/2) x =
      affineEndpoints ((3*a+b)/4) ((a+3*b)/4) u v x := by
  unfold affineEndpoints
  have h₁ : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [show (a+3*b)/4-(3*a+b)/4 = (b-a)/2 by ring]
  field_simp [h₁]
  ring

/-- The factorial tail has support only on its three explicit layers. -/
def factorialTailWeight (P : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 3, max 0 (140-(j+1 : ℕ)*P)

private theorem padicValNat_factorial_eq_div {m p : ℕ} [Fact p.Prime]
    (h : m < p*p) : padicValNat p m.factorial = m/p := by
  have hp : p.Prime := Fact.out
  have hq : m/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr h
  rw [← padicValNat_mul_div_factorial, padicValNat_factorial_mul]
  rw [padicValNat.eq_zero_of_not_dvd (by
    rw [hp.dvd_factorial]
    exact not_le_of_gt hq)]
  simp

private theorem div_eq_sum_three {m p : ℕ} (hp : 0 < p) (h : m < 4*p) :
    m/p = ∑ j ∈ range 3, if (j+1)*p ≤ m then 1 else 0 := by
  have hd : m/p < 4 := (Nat.div_lt_iff_lt_mul hp).mpr h
  simp only [← Nat.le_div_iff_mul_le hp]
  generalize m/p = d at *
  interval_cases d <;> decide

private theorem factorial_layer_count (N k : ℕ) :
    2 * (∑ i ∈ range N, if k ≤ 2*i then 1 else 0) ≤ 2*N-k := by
  have hf : (range N).filter (fun i => k ≤ 2*i) = Ico ((k+1)/2) N := by
    ext i
    simp only [mem_filter,mem_range,Finset.mem_Ico]
    omega
  have hsum : (∑ i ∈ range N, if k ≤ 2*i then 1 else 0) =
      ((range N).filter (fun i => k ≤ 2*i)).card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [hsum,hf,Nat.card_Ico]
  omega

/-- The square of the even-basis factorial factor costs at most the three
positive-part layers used in the frozen tail certificate. -/
theorem factorial_basis_cost_le (n p : ℕ) [Fact p.Prime] (h46 : 46*n < p)
    (hsquare : 140*n ≤ p*p) :
    2 * (∑ i ∈ range (70*n), padicValNat p (2*i).factorial) ≤
      ∑ j ∈ range 3, (140*n-(j+1)*p) := by
  have hp : p.Prime := Fact.out
  have hvals (i : ℕ) (hi : i ∈ range (70*n)) :
      padicValNat p (2*i).factorial =
        ∑ j ∈ range 3, if (j+1)*p ≤ 2*i then 1 else 0 := by
    have hi' := mem_range.mp hi
    rw [padicValNat_factorial_eq_div (by omega)]
    apply div_eq_sum_three hp.pos
    omega
  rw [Finset.sum_congr rfl hvals,Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    simpa only [show 2*(70*n)=140*n by omega] using factorial_layer_count (70*n) ((j+1)*p)

/-- Exact integral budget of one checked factorial-tail layer. -/
theorem factorialTail_checked_integral {r : FactorialTailRow}
    (ok : checkFactorialTail r = true) :
    (∫ P in (46 : ℝ)..(140/(r.k : ℝ)), 140-(r.k : ℝ)*P) / 3220 ≤
      (factorialUpper r : ℝ) := by
  have h : 0 < r.k ∧ r.k ≤ 3 ∧ r.upperDen ≠ 0 ∧
      (140-46*r.k)^2*r.upperDen ≤ r.upperNum*6440*r.k := by
    simpa [checkFactorialTail,and_assoc] using ok
  have hk : 0 < (r.k : ℝ) := by exact_mod_cast h.1
  have hd : 0 < (r.upperDen : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h.2.2.1
  have hs : 46*r.k ≤ 140 := by omega
  have hreal : (140-46*(r.k : ℝ))^2*r.upperDen ≤ (r.upperNum : ℝ)*6440*r.k := by
    exact_mod_cast h.2.2.2
  simp only [sub_eq_add_neg, ← neg_mul, add_comm (140 : ℝ)]
  rw [integral_affine_exact]
  have he : (140/(r.k : ℝ)-46) *
      (-(r.k : ℝ)*((46+140/(r.k : ℝ))/2)+140) / 3220 =
      (140-46*(r.k : ℝ))^2/(6440*(r.k : ℝ)) := by
    field_simp
    ring
  rw [he]
  unfold factorialUpper upperRat
  rw [Rat.cast_divInt,Int.cast_natCast,Int.cast_natCast]
  apply (div_le_div_iff₀ (by positivity) hd).mpr
  simpa only [mul_assoc] using hreal

private theorem cast_toNat_int {x : ℤ} (hx : 0 ≤ x) : (x.toNat : ℝ) = (x : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hx

/-- The integer tail checker encodes the exact clipped-affine layer mean. -/
theorem highLayer_integral (a b : ℝ) (hab : a < b) (u v D : ℤ)
    (hD : 0 < D) (h₁ : 0 ≤ 3*u-v) (h₂ : 0 ≤ 3*v-u) :
    (∫ P in a..b, min 70
      (affineEndpoints a b ((3*(u : ℝ)-v)/(2*D)) ((3*(v : ℝ)-u)/(2*D)) P)) =
    (b-a)*((highLayer u v D).1 : ℝ)/((highLayer u v D).2 : ℝ) := by
  let l : ℤ := 3*u-v
  let r : ℤ := 3*v-u
  let lo := min l r
  let hi := max l r
  let cap : ℤ := 140*D
  have hn : 0 < (2 : ℝ)*(D : ℝ) := by exact_mod_cast (show (0 : ℤ) < 2*D by omega)
  have hcap : (cap : ℝ)/(2*(D : ℝ)) = 70 := by dsimp [cap]; push_cast; field_simp; norm_num
  have hleft : (l : ℝ)/(2*(D : ℝ)) = (3*(u : ℝ)-v)/(2*D) := by push_cast [l]; rfl
  have hright : (r : ℝ)/(2*(D : ℝ)) = (3*(v : ℝ)-u)/(2*D) := by push_cast [r]; rfl
  have hlo : min ((l : ℝ)/(2*(D : ℝ))) ((r : ℝ)/(2*(D : ℝ))) = (lo : ℝ)/(2*D) := by
    rw [min_div_div_right hn.le]
    norm_cast
  have hhi : max ((l : ℝ)/(2*(D : ℝ))) ((r : ℝ)/(2*(D : ℝ))) = (hi : ℝ)/(2*D) := by
    rw [max_div_div_right hn.le]
    norm_cast
  have cross : (lo : ℝ)/(2*(D : ℝ)) < 70 ∧ 70 < (hi : ℝ)/(2*(D : ℝ)) ↔
      lo < cap ∧ cap < hi := by
    rw [← hcap, div_lt_div_iff_of_pos_right hn, div_lt_div_iff_of_pos_right hn]
    norm_cast
  have hlow : 0 ≤ lo := le_min h₁ h₂
  have htop : 0 ≤ cap := by dsimp [cap]; omega
  rw [← hleft,← hright,integral_cap_affineEndpoints _ _ _ _ _ hab,hlo,hhi]
  have hLayer : highLayer u v D =
      if lo < cap ∧ cap < hi then
        ((2*cap*(hi-lo)-(cap-lo)^2).toNat,(4*D*(hi-lo)).toNat)
      else ((min cap l+min cap r).toNat,(4*D).toNat) := by
    simp [highLayer,l,r,lo,hi,cap,Bool.and_eq_true]
  rw [hLayer]
  by_cases hc : lo < cap ∧ cap < hi
  · rw [ite_eq_left (cross.mpr hc),ite_eq_left hc]
    have hdelta : 0 < hi-lo := by omega
    have hbound : (cap-lo)^2 ≤ cap*(hi-lo) := by
      rw [pow_two]
      exact mul_le_mul (by omega) (by omega) (by omega) htop
    have hneg : 0 ≤ 2*cap*(hi-lo)-(cap-lo)^2 := by
      nlinarith only [hbound,mul_nonneg htop hdelta.le]
    have hden : 0 ≤ 4*D*(hi-lo) := by positivity
    simp only [cast_toNat_int hneg,cast_toNat_int hden]
    push_cast
    have hδ : (hi : ℝ)-(lo : ℝ) ≠ 0 := by exact_mod_cast hdelta.ne'
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [← hcap]
    push_cast
    field_simp <;> ring
  · rw [ite_eq_right (fun h => hc (cross.mp h)),ite_eq_right hc]
    have hnum : 0 ≤ min cap l+min cap r := add_nonneg (le_min htop h₁) (le_min htop h₂)
    have hden : 0 ≤ 4*D := by omega
    simp only [cast_toNat_int hnum,cast_toNat_int hden]
    rw [← hcap,min_div_div_right hn.le,min_div_div_right hn.le]
    push_cast
    have hc₁ : min (cap : ℝ) (l : ℝ) = (min cap l : ℤ) := by norm_cast
    have hc₂ : min (cap : ℝ) (r : ℝ) = (min cap r : ℤ) := by norm_cast
    rw [hc₁,hc₂]
    field_simp <;> ring

/-- Integer scale used to evaluate a high room at its two quarter points. -/
def highRowScale (r : HighRow) : ℤ := (8*r.a.den*r.b.den : ℕ)

/-- Each pair records the corresponding height at the two quarter points. -/
def highQuarterHeights (r : HighRow) : List (ℤ × ℤ) :=
  let x := r.a.num*r.b.den
  let y := r.b.num*r.a.den
  let D := highRowScale r
  let p : Int := (2*(3*x+y) : Nat)
  let q : Int := (2*(x+3*y) : Nat)
  let s := criticalHighSegments p D
  let t := criticalHighSegments q D
  (List.range 14).map (fun (k : Nat) =>
    let j := (k : Int)+1
    (highHeight p D j s,highHeight q D j t))

def highRowRate (r : HighRow) (P : ℝ) : ℝ :=
  let D := (highRowScale r : ℝ)
  ((highQuarterHeights r).map (fun (u,v) =>
    min 70 (affineEndpoints (endpoint r.a) (endpoint r.b)
      ((3*(u : ℝ)-v)/(2*D)) ((3*(v : ℝ)-u)/(2*D)) P))).sum

private theorem highLayer_den_pos (u v D : ℤ) (hD : 0 < D) :
    0 < (highLayer u v D).2 := by
  unfold highLayer
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have he : 0 < max (3*u-v) (3*v-u)-min (3*u-v) (3*v-u) := by omega
    have hp := mul_pos (show 0 < 4*D by omega) he
    omega
  · omega

private theorem foldFraction_eq_sum (ps : List (ℕ × ℕ)) (a : ℕ × ℕ)
    (ha : 0 < a.2) (hp : ∀ y ∈ ps, 0 < y.2) :
    0 < (ps.foldl combineFraction a).2 ∧
      ((ps.foldl combineFraction a).1 : ℝ)/(ps.foldl combineFraction a).2 =
        (a.1 : ℝ)/a.2+(ps.map (fun y => (y.1 : ℝ)/y.2)).sum := by
  induction ps generalizing a with
  | nil => simp [ha]
  | cons y ys ih =>
    have hy := hp y (List.mem_cons_self ..)
    have hn₁ : (a.2 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have hn₂ : (y.2 : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
    have he : ((combineFraction a y).1 : ℝ)/(combineFraction a y).2 =
        (a.1 : ℝ)/a.2+(y.1 : ℝ)/y.2 := by
      simp only [combineFraction,Nat.cast_add,Nat.cast_mul]
      field_simp
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    obtain ⟨hd,hval⟩ := ih (combineFraction a y) (Nat.mul_pos ha hy)
      (fun u hu => hp u (List.mem_cons_of_mem y hu))
    exact ⟨hd,hval.trans (by rw [he,add_assoc])⟩

private theorem continuous_listSum {α : Type*} (l : List α) (f : α → ℝ → ℝ)
    (hf : ∀ y ∈ l, Continuous (f y)) :
    Continuous (fun x => (l.map (fun y => f y x)).sum) := by
  induction l with
  | nil => simpa only [List.map_nil,List.sum_nil] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | cons y ys ih =>
    have h := (hf y (List.mem_cons_self ..)).add
      (ih (fun v hv => hf v (List.mem_cons_of_mem y hv)))
    change Continuous (fun x => f y x+(ys.map (fun z => f z x)).sum) at h
    simpa only [List.map_cons,List.sum_cons] using h

private theorem integral_listSum_eq {α : Type*} (l : List α) (f : α → ℝ → ℝ)
    (hf : ∀ y ∈ l, Continuous (f y)) (a b : ℝ) :
    (∫ x in a..b, (l.map (fun y => f y x)).sum) =
      (l.map (fun y => ∫ x in a..b, f y x)).sum := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    have hy := hf y (List.mem_cons_self ..)
    have ht (z) (hz : z ∈ ys) := hf z (List.mem_cons_of_mem y hz)
    rw [intervalIntegral.integral_add (hy.intervalIntegrable a b)
      ((continuous_listSum ys f ht).intervalIntegrable a b), ih ht]

theorem highRowRate_continuous (r : HighRow) : Continuous (highRowRate r) := by
  apply continuous_listSum
  intro x _
  obtain ⟨u,v⟩ := x
  unfold affineEndpoints
  fun_prop

/-- The actual finite high-row checker bounds the sum of the fourteen
linearly interpolated and clipped layer integrals. -/
theorem high_checked_integral {r : HighRow} (ok : checkHighRow r = true) :
    (∫ x in endpoint r.a..endpoint r.b, highRowRate r x)/3220 ≤ (highUpper r : ℝ) := by
  let D := highRowScale r
  let layers := highQuarterHeights r
  let parts := layers.map (fun (u,v) => highLayer u v D)
  let frac := parts.foldl combineFraction (0,1)
  have hok : validInterval r.a r.b = true ∧ 46*r.a.den ≤ r.a.num ∧
      r.b.num ≤ 54*r.b.den ∧ r.upperDen ≠ 0 ∧
      layers.all (fun (u,v) => 0 ≤ 3*u-v && 0 ≤ 3*v-u) = true ∧
      frac.1*(widthParts r.a r.b).1*r.upperDen ≤
        r.upperNum*frac.2*(widthParts r.a r.b).2*3220 := by
    unfold checkHighRow at ok
    simpa only [highQuarterHeights,highRowScale,D,layers,parts,frac,
      Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,and_assoc,List.foldl_map,Function.comp_def] using ok
  obtain ⟨hda,hdb,hab⟩ := validInterval_sound hok.1
  have hD : 0 < D := by
    change 0 < ((8*r.a.den*r.b.den : ℕ) : ℤ)
    exact_mod_cast (show 0 < 8*r.a.den*r.b.den by positivity)
  have hp : ∀ y ∈ parts, 0 < y.2 := by
    intro y hy
    obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hy
    exact highLayer_den_pos _ _ _ hD
  obtain ⟨hf,he⟩ := foldFraction_eq_sum parts (0,1) (by decide) hp
  change 0 < frac.2 at hf
  have he' : (frac.1 : ℝ)/frac.2 =
      (layers.map (fun (u,v) => ((highLayer u v D).1 : ℝ)/(highLayer u v D).2)).sum := by
    simpa only [parts,frac,List.map_map,Function.comp_def,Nat.cast_zero,zero_div,zero_add] using he
  have hev : (∫ x in endpoint r.a..endpoint r.b, highRowRate r x) =
      (endpoint r.b-endpoint r.a)*((frac.1 : ℝ)/frac.2) := by
    unfold highRowRate
    rw [integral_listSum_eq]
    · rw [he',← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      obtain ⟨u,v⟩ := x
      have hxy := List.all_eq_true.mp hok.2.2.2.2.1 (u,v) hx
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hxy
      simpa only [mul_div_assoc] using highLayer_integral _ _ hab u v D hD hxy.1 hxy.2
    · intro x _
      obtain ⟨u,v⟩ := x
      unfold affineEndpoints
      fun_prop
  have hw : 0 < ((widthParts r.a r.b).2 : ℝ) := by
    exact_mod_cast (show 0 < r.a.den*r.b.den by positivity)
  have hd : 0 < (frac.2 : ℝ) := by exact_mod_cast hf
  have hu : 0 < (r.upperDen : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hok.2.2.2.1
  rw [hev,← widthParts_sound hok.1,div_mul_div_comm,div_div]
  simp only [highUpper,upperRat,Rat.cast_divInt,Int.cast_natCast]
  apply (div_le_div_iff₀ (by positivity) hu).2
  have hreal : (frac.1 : ℝ)*(widthParts r.a r.b).1*r.upperDen ≤
      (r.upperNum : ℝ)*frac.2*(widthParts r.a r.b).2*3220 := by
    exact_mod_cast hok.2.2.2.2.2
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hreal

theorem highSite_integral_budget :
    (highRows.map (fun r => (∫ P in endpoint r.a..endpoint r.b, highRowRate r P)/3220)).sum ≤
      (upperSum highUpper highRows : ℝ) :=
  rowSum_le_upperSum highRows _ highUpper (fun r hr =>
    high_checked_integral (List.all_eq_true.mp highTail_checked.1 r hr))

theorem factorialTail_integral_budget :
    (factorialTailRows.map (fun r =>
      (∫ P in (46 : ℝ)..(140/(r.k : ℝ)), 140-(r.k : ℝ)*P)/3220)).sum ≤
      (upperSum factorialUpper factorialTailRows : ℝ) :=
  rowSum_le_upperSum factorialTailRows _ factorialUpper (fun r hr =>
    factorialTail_checked_integral (List.all_eq_true.mp highTail_checked.2 r hr))

theorem highSiteBand_cover {P : ℝ} (hl : 46 < P) (hu : P ≤ 54) :
    ∃ r ∈ highRows, endpoint r.a < P ∧ P ≤ endpoint r.b :=
  checkBandChain_find HighRow.a HighRow.b highRows_chain
    (by simpa [endpoint] using hl) (by simpa [endpoint] using hu)

end OddZetaFour.G46.Arithmetic
