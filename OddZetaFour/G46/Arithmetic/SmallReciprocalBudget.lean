import OddZetaFour.G46.Arithmetic.SmallHurwitzRate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Certified real reciprocal-integral bounds for small-band rows. -/

noncomputable section

open Finset Set MeasureTheory

namespace OddZetaFour.G46.Arithmetic

-- Reciprocal substitution from OddZetaSix.SixPeriodicRate (MIT).
private theorem small_integral_inv_sub (g : ℝ → ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hg : ContinuousOn g (Set.Icc (1 / y) (1 / x))) :
    (∫ u in (1 / y)..(1 / x), g u) = ∫ t in x..y, g (1 / t) * (1 / t ^ 2) := by
  have hy : 0 < y := hx.trans_le hxy
  have hderiv : ∀ t ∈ Set.uIcc x y, HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    have ht0 : t ≠ 0 := (hx.trans_le ht.1).ne'
    exact hasDerivAt_inv ht0
  have hcont_d : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.uIcc x y) := by
    rw [Set.uIcc_of_le hxy]
    intro t ht
    have ht0 : t ≠ 0 := (hx.trans_le ht.1).ne'
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    fun_prop (disch := assumption)
  have hcont_g : ContinuousOn g ((fun s : ℝ => s⁻¹) '' Set.uIcc x y) := by
    apply hg.mono
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le hxy] at ht
    have htpos : 0 < t := hx.trans_le ht.1
    exact ⟨by rw [one_div]; exact inv_anti₀ htpos ht.2,
           by rw [one_div]; exact inv_anti₀ hx ht.1⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := x) (b := y)
    (f := fun s : ℝ => s⁻¹) (f' := fun t : ℝ => -(t ^ 2)⁻¹) (g := g)
    hderiv hcont_d hcont_g
  rw [intervalIntegral.integral_symm y⁻¹ x⁻¹] at hsub
  dsimp only [Function.comp_def] at hsub
  simp only [one_div]
  have hneg : (∫ t in x..y, g t⁻¹ * (t ^ 2)⁻¹) = -(∫ t in x..y, g t⁻¹ * -(t ^ 2)⁻¹) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; ext t; ring
  rw [hneg, hsub, neg_neg]

open Certificate

/-- Exact left-endpoint offset for the inverse-prime translates of a tile. -/
def smallStartLevel (r : SmallRow) : ℕ :=
  if 11*r.a.num < 9*r.a.den then 2 else 1

def smallMidF (r : SmallRow) : ℝ := ((smallMidScores r).1 : ℝ)/smallMidScale r
def smallMidG (r : SmallRow) : ℝ := ((smallMidScores r).2 : ℝ)/smallMidScale r

theorem smallHurwitzStart_eq (r : SmallRow) :
    smallHurwitzStart r = r.a.num+smallStartLevel r*r.a.den := by
  rfl

theorem smallStartLevel_pos (r : SmallRow) : 0 < smallStartLevel r := by
  unfold smallStartLevel
  split <;> omega

theorem smallStartLevel_eq (r : SmallRow) (hd : 0 < r.a.den) :
    smallStartLevel r = if endpoint r.a < 9/11 then 2 else 1 := by
  have hdR : 0 < (r.a.den : ℝ) := by exact_mod_cast hd
  have ht : (11*r.a.num < 9*r.a.den) ↔ endpoint r.a < 9/11 := by
    unfold endpoint
    rw [div_lt_div_iff₀ hdR (by norm_num : (0 : ℝ) < 11)]
    rw [mul_comm (r.a.num : ℝ) 11]
    exact_mod_cast (show (11*r.a.num < 9*r.a.den) ↔ (11*r.a.num < 9*r.a.den) from Iff.rfl)
  simp only [smallStartLevel, ht]

/-- The accepted cross-product is exactly an inequality in real
units using the frozen midpoint moments and the rounded Hurwitz sums. -/
theorem small_check_real_budget {r : SmallRow} (ok : checkSmallRow r = true) :
    (endpoint r.b-endpoint r.a)/46 *
      (smallMidF r * (((r.hurwitz.map Prod.fst).sum : ℝ)/10^26) +
       (smallMidF r+smallMidG r) * (((r.hurwitz.map Prod.snd).sum : ℝ)/10^26)/140) ≤
      (r.upperUnits : ℝ)/10^18 := by
  have hvalid := (small_check_sound ok).1
  have hx := (small_check_sound ok).2.2.2
  obtain ⟨hda,hdb,_⟩ := validInterval_sound hvalid
  let w := (widthParts r.a r.b).1
  let v := (widthParts r.a r.b).2
  let d := smallMidScale r
  let f := (smallMidScores r).1
  let g := (smallMidScores r).2
  let h2 := (r.hurwitz.map Prod.fst).sum
  let h3 := (r.hurwitz.map Prod.snd).sum
  have hVR : 0 < (v : ℝ) := by
    have hv : 0 < v := by unfold v widthParts; exact Nat.mul_pos hda hdb
    exact_mod_cast hv
  have hDR : 0 < (d : ℝ) := by
    have hd : 0 < d := by
      have h := midpointParts_pos hvalid
      unfold d smallMidScale
      omega
    exact_mod_cast hd
  have H : (10^18 : ℝ)*w*(140*(f : ℝ)*h2+((f : ℝ)+g)*h3) ≤
      (r.upperUnits : ℝ)*v*46*d*140*10^26 := by
    change 10^18*w*(140*f*h2+(f+g)*h3) ≤ r.upperUnits*v*46*d*140*10^26 at hx
    exact_mod_cast hx
  rw [← widthParts_sound hvalid]
  change (w/v : ℝ)/46 *
      ((f/d : ℝ)*(h2/10^26) + ((f/d : ℝ)+(g/d : ℝ))*(h3/10^26)/140) ≤ _
  calc
    _ = ((w : ℝ)*(140*(f : ℝ)*h2+((f : ℝ)+g)*h3))/((v : ℝ)*46*d*140*10^26) := by
      field_simp [hVR.ne',hDR.ne']
      <;> ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [H]

private theorem smallRow_Hurwitz_bounds {r : SmallRow} (ok : checkSmallRow r = true) :
    let x := endpoint r.a + (smallStartLevel r : ℝ)
    (∑' j : ℕ, 1/(x+j)^2) ≤ ((r.hurwitz.map Prod.fst).sum : ℝ)/(10^26) ∧
    (∑' j : ℕ, 1/(x+j)^3) ≤ ((r.hurwitz.map Prod.snd).sum : ℝ)/(10^26) := by
  have ha := (validInterval_sound (small_check_sound ok).1).1
  have haR : (r.a.den : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : ((smallHurwitzStart r : ℕ) : ℝ)/(r.a.den : ℝ) =
      endpoint r.a + (smallStartLevel r : ℝ) := by
    rw [smallHurwitzStart_eq, endpoint]
    push_cast
    field_simp [haR]
  simpa only [he] using small_check_hurwitz_series_bounds ok ha

/-- The actual infinite Hurwitz moments satisfy the certified real row
budget, as an immediate consequence of the 20-term witnesses. -/
theorem small_row_Hurwitz_budget {r : SmallRow} (ok : checkSmallRow r = true) :
    let a := endpoint r.a
    let x := a + (smallStartLevel r : ℝ)
    (endpoint r.b-a)/46 *
      (smallMidF r * (∑' j : ℕ, 1/(x+j)^2) +
       (smallMidF r+smallMidG r)*(∑' j : ℕ, 1/(x+j)^3)/140) ≤
      (r.upperUnits : ℝ)/10^18 := by
  obtain ⟨h2,h3⟩ := smallRow_Hurwitz_bounds ok
  have hw : 0 ≤ endpoint r.b-endpoint r.a :=
    sub_nonneg.mpr (validInterval_sound (small_check_sound ok).1).2.2.le
  have hf : 0 ≤ smallMidF r := by unfold smallMidF; positivity
  have hg : 0 ≤ smallMidG r := by unfold smallMidG; positivity
  apply le_trans _ (small_check_real_budget ok)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h2 hf)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (add_nonneg hf hg)) (by norm_num)))
    (by positivity)

/-- Actual interval majorant if the two period moments have been supplied
as affine functions of the inverse-prime coordinate. -/
def reciprocalTileMajorant (f g : ℝ → ℝ) (k : ℕ) (P : ℝ) : ℝ :=
  70*f (1/P-k)+P/2*(f (1/P-k)+g (1/P-k))

theorem reciprocalTileMajorant_continuousOn (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (k : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (reciprocalTileMajorant f g k) (Icc a b) := by
  intro x hx
  have hn : x ≠ 0 := (ha.trans_le hx.1).ne'
  unfold reciprocalTileMajorant
  fun_prop (disch := assumption)

/-- The reciprocal change of variables and the two affine mean values
are sufficient for the normalized small-window contribution. -/
theorem reciprocalTile_integral_le (f g : ℝ → ℝ) (k : ℕ)
    (a b F G : ℝ) (hab : a ≤ b) (ha : 0 < (k : ℝ)+a)
    (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ x ∈ Icc a b, 0 ≤ f x) (hG : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hmeanF : (∫ x in a..b,f x)=(b-a)*F)
    (hmeanG : (∫ x in a..b,g x)=(b-a)*G) :
    (∫ P in 1/((k : ℝ)+b)..1/((k : ℝ)+a),reciprocalTileMajorant f g k P)/3220 ≤
      (b-a)/46*(F/((k : ℝ)+a)^2+(F+G)/(140*((k : ℝ)+a)^3)) := by
  have hkOrder : (k : ℝ)+a ≤ k+b := by linarith
  let H (y : ℝ) := reciprocalTileMajorant f g k (1/y)*(1/y^2)
  let J (x : ℝ) := (70*(1/((k : ℝ)+a)^2))*f x + ((1/((k : ℝ)+a)^3)/2)*(f x+g x)
  have Hcont : ContinuousOn (fun x : ℝ => H (k+x)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx
    have hk : (k : ℝ)+x ≠ 0 := by linarith [hx.1]
    unfold H reciprocalTileMajorant
    simp only [one_div_one_div,add_sub_cancel_left]
    fun_prop (disch := first | exact hf | exact hg | exact hk | exact pow_ne_zero _ hk)
  have Jcont : Continuous J := by unfold J; fun_prop
  have hc :
      (∫ P in 1/((k : ℝ)+b)..1/((k : ℝ)+a),reciprocalTileMajorant f g k P) =
        ∫ x in a..b,H (k+x) := by
    have hb := ha.trans_le hkOrder
    rw [small_integral_inv_sub _ ha hkOrder
      (reciprocalTileMajorant_continuousOn _ _ hf hg _ (one_div_pos.mpr hb))]
    exact (intervalIntegral.integral_comp_add_left H (k : ℝ)).symm
  have hs : (∫ x in a..b,H (k+x)) ≤ ∫ x in a..b,J x := by
    apply intervalIntegral.integral_mono_on hab Hcont.intervalIntegrable (Jcont.intervalIntegrable _ _)
    intro x hx
    have hkx : (k : ℝ)+a ≤ k+x := by linarith [hx.1]
    have hx' := ha.trans_le hkx
    have he1 := one_div_le_one_div_of_le (pow_pos ha 2) (pow_le_pow_left₀ ha.le hkx 2)
    have he2 := one_div_le_one_div_of_le (pow_pos ha 3) (pow_le_pow_left₀ ha.le hkx 3)
    have hF' := mul_le_mul_of_nonneg_right he1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 70) (hF x hx))
    have hG' := mul_le_mul_of_nonneg_right he2 (add_nonneg (hF x hx) (hG x hx))
    have he :
        H (k+x) = (1/((k : ℝ)+x)^2)*(70*f x)+(1/((k : ℝ)+x)^3)*(f x+g x)/2 := by
      dsimp [H,reciprocalTileMajorant]
      rw [one_div_one_div,add_sub_cancel_left]
      field_simp [hx'.ne']
    rw [he]
    dsimp only [J]
    linarith only [hF',hG']
  rw [hc]
  refine (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 3220)).trans_eq ?_
  have hi : IntervalIntegrable (fun x => f x+g x) volume a b :=
    (hf.intervalIntegrable a b).add (hg.intervalIntegrable a b)
  unfold J
  rw [intervalIntegral.integral_add ((hf.intervalIntegrable a b).const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b),hmeanF,hmeanG]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end OddZetaFour.G46.Arithmetic
