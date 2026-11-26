import OddZetaSix.B40a.Analysis.Curvature
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact

/-! A clipped branch with an outside curvature bound keeps the corresponding
quadratic convexity even when one panel crosses the clipping circle. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Set Filter
open scoped Topology

private def secantLine (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  ((b-t)*f a+(t-a)*f b)/(b-a)

private theorem secant_bound {f g : ℝ → ℝ} {a b t : ℝ}
    (hab : a<b) (ht : t∈Icc a b) (hf : ConvexOn ℝ (Icc a b) f)
    (ha : f a ≤ g a) (hb : f b ≤ g b) :
    f t ≤ secantLine g a b t := by
  let u := (b-t)/(b-a)
  let v := (t-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.2) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have huv : u+v=1 := by
    unfold u v
    field_simp [hd.ne']
    <;> ring
  have ht' : u*a+v*b=t := by
    unfold u v
    field_simp [hd.ne']
    <;> ring
  have H := hf.2 ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hu hv huv
  simp only [smul_eq_mul,ht'] at H
  refine H.trans ((add_le_add (mul_le_mul_of_nonneg_left ha hu)
    (mul_le_mul_of_nonneg_left hb hv)).trans_eq ?_)
  unfold secantLine u v
  ring

private theorem secant_affine (f : ℝ → ℝ) (a b u v t : ℝ) (huv : u < v) :
    secantLine (secantLine f a b) u v t = secantLine f a b t := by
  unfold secantLine
  field_simp [(sub_pos.mpr huv).ne']
  <;> ring

/-- Convexity of a continuous upper branch follows from convexity on the
interval components where it exceeds a convex lower branch. -/
theorem convexOn_contact {f q : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hq : Continuous q) (hqconv : ConvexOn ℝ (Icc a b) q)
    (hlo : ∀ t ∈ Icc a b, q t ≤ f t)
    (hconv : ∀ u v, Icc u v ⊆ Icc a b →
      (∀ t ∈ Ioo u v, q t < f t) → ConvexOn ℝ (Icc u v) f) :
    ConvexOn ℝ (Icc a b) f := by
  apply convexOn_of_slope_mono_adjacent (convex_Icc a b)
  intro x z y hx hy hxz hzy
  have hxy : x<y := hxz.trans hzy
  let L := secantLine f x y
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hqL (v : ℝ) (hv : v∈Icc x y) : q v ≤ L v :=
    secant_bound hxy hv (hqconv.subset hsub (convex_Icc _ _)) (hlo x hx) (hlo y hy)
  suffices hz : f z ≤ L z by
    have h := (le_div_iff₀ (sub_pos.mpr hxy)).mp hz
    change (f z - f x) / (z - x) ≤ (f y - f z) / (y - z)
    apply (div_le_div_iff₀ (sub_pos.mpr hxz) (sub_pos.mpr hzy)).mpr
    nlinarith only [h]
  by_cases hqz : f z ≤ q z
  · exact hqz.trans (hqL z ⟨hxz.le,hzy.le⟩)
  have hu : ∃ u∈Icc x z, u<z ∧ f u≤L u ∧ ∀ t∈Ioc u z, q t < f t := by
    let C := Icc x z ∩ {t | f t ≤ q t}
    by_cases hC : C.Nonempty
    · have hc : IsCompact C := isCompact_Icc.inter_right (isClosed_le hf hq)
      obtain ⟨u,hu,huMax⟩ := hc.exists_isMaxOn hC continuous_id.continuousOn
      have huz : u < z := lt_of_le_of_ne hu.1.2 (fun he => hqz (he ▸ hu.2))
      refine ⟨u,hu.1,huz,hu.2.trans (hqL u ⟨hu.1.1,huz.le.trans hzy.le⟩),?_⟩
      intro t ht
      apply lt_of_not_ge
      intro h
      have hC' : t ∈ C := ⟨⟨hu.1.1.trans ht.1.le,ht.2⟩,h⟩
      exact (not_le_of_gt ht.1) (huMax hC')
    · refine ⟨x,⟨le_rfl,hxz.le⟩,hxz,?_ ,?_⟩
      · unfold L secantLine
        simp [(sub_pos.mpr hxy).ne']
      · intro t ht
        exact lt_of_not_ge fun h => hC ⟨t,⟨ht.1.le,ht.2⟩,h⟩
  have hv : ∃ v∈Icc z y, z<v ∧ f v≤L v ∧ ∀ t∈Ico z v, q t < f t := by
    let C := Icc z y ∩ {t | f t ≤ q t}
    by_cases hC : C.Nonempty
    · have hc : IsCompact C := isCompact_Icc.inter_right (isClosed_le hf hq)
      obtain ⟨v,hv,hvMin⟩ := hc.exists_isMinOn hC continuous_id.continuousOn
      have hzv : z < v := lt_of_le_of_ne hv.1.1 (fun he => hqz (he.symm ▸ hv.2))
      refine ⟨v,hv.1,hzv,hv.2.trans (hqL v ⟨hxz.le.trans hzv.le,hv.1.2⟩),?_⟩
      intro t ht
      apply lt_of_not_ge
      intro h
      have hC' : t ∈ C := ⟨⟨ht.1,ht.2.le.trans hv.1.2⟩,h⟩
      exact (not_le_of_gt ht.2) (hvMin hC')
    · refine ⟨y,⟨hzy.le,le_rfl⟩,hzy,?_ ,?_⟩
      · unfold L secantLine
        simp [mul_comm, (sub_pos.mpr hxy).ne']
      · intro t ht
        exact lt_of_not_ge fun h => hC ⟨t,⟨ht.1,ht.2.le⟩,h⟩
  obtain ⟨u,hu,huz,huL,huI⟩ := hu
  obtain ⟨v,hv,hzv,hvL,hvI⟩ := hv
  have hfuv := hconv u v (Icc_subset_Icc (hx.1.trans hu.1) (hv.2.trans hy.2))
    (fun t ht => if htz : t ≤ z then huI t ⟨ht.1,htz⟩ else hvI t ⟨(le_of_not_ge htz),ht.2⟩)
  exact (secant_bound (huz.trans hzv) ⟨huz.le,hzv.le⟩ hfuv huL hvL).trans_eq
    (secant_affine f x y u v z (huz.trans hzv))

/-- An outside lower Hessian bound controls the clipped log. The only extra
sign needed when the inner branch can occur is that the lower bound is nonpositive. -/
theorem clipped_log_convex {g g' g'' : ℝ → ℝ} {r lower : ℝ} (hr : 0 < r)
    (hc : Continuous g) (h₁ : ∀ t, HasDerivAt g (g' t) t)
    (h₂ : ∀ t, HasDerivAt g' (g'' t) t)
    (hb : ∀ t∈Ioo (0:ℝ) 1, r < g t →
      lower ≤ g'' t/g t-(g' t/g t)^2)
    (hs : lower ≤ 0 ∨ ∀ t∈Ioo (0:ℝ) 1, r < g t) :
    ConvexOn ℝ (Icc 0 1) (fun t => Real.log (max r (g t)) - lower*t^2/2) := by
  let clip := fun t : ℝ => Real.log (max r (g t))
  have cclip : Continuous clip := (continuous_const.max hc).log
    (fun _ => (hr.trans_le (le_max_left _ _)).ne')
  have hderiv (t : ℝ) (ht : r<g t) : HasDerivAt clip (g' t/g t) t := by
    have he : ∀ᶠ u in 𝓝 t, r < g u := hc.continuousAt.eventually (lt_mem_nhds ht)
    apply ((h₁ t).log (hr.trans ht).ne').congr_of_eventuallyEq
    exact he.mono (fun u hu => by simp [clip,max_eq_right hu.le])
  have hderiv₂ (t : ℝ) (ht : r<g t) :
      HasDerivAt (fun u => g' u/g u) (g'' t/g t-(g' t/g t)^2) t := by
    apply ((h₂ t).div (h₁ t) (hr.trans ht).ne').congr_deriv
    field_simp [(hr.trans ht).ne']
    <;> ring
  have hlocal {u v : ℝ} (hsub : Icc u v ⊆ Icc 0 1)
      (hpos : ∀ t∈Ioo u v, r<g t) :
      ConvexOn ℝ (Icc u v) (fun t=>clip t - lower*t^2/2) := by
    have hI : Ioo u v ⊆ Ioo (0:ℝ) 1 := by
      intro t ht
      have h := ht.1.le.trans ht.2.le
      exact ⟨(hsub ⟨le_rfl,h⟩).1.trans_lt ht.1, ht.2.trans_le (hsub ⟨h,le_rfl⟩).2⟩
    have H := OddZetaSix.B40a.convexOn_quadratic_of_lower_curvature
      (f:=clip) (K:=-lower) cclip.continuousOn
      (fun t ht => hderiv t (hpos t ht)) (fun t ht => hderiv₂ t (hpos t ht))
      (fun t ht => by simpa using hb t (hI ht) (hpos t ht))
    convert H using 1
    funext t
    ring
  rcases hs with hs|hs
  · let q := fun t : ℝ => Real.log r - lower*t^2/2
    have hq : Continuous q := by unfold q; fun_prop
    have hqconv : ConvexOn ℝ (Icc (0:ℝ) 1) q := by
      have hs' : 0 ≤ -lower/2 := by linarith
      have H := (((show Even 2 by decide).convexOn_pow (𝕜 := ℝ)).subset
        (Set.subset_univ (Icc (0:ℝ) 1)) (convex_Icc _ _)).smul hs'
      refine (H.add_const (Real.log r)).congr ?_
      intro t _
      simp only [q, Pi.add_apply, smul_eq_mul]
      ring
    apply convexOn_contact (f:=fun t=>clip t-lower*t^2/2) (q:=q)
      (by fun_prop) hq hqconv
    · intro t _
      exact sub_le_sub_right (Real.log_le_log hr (le_max_left _ _)) _
    · intro u v hsub hlt
      apply hlocal hsub
      intro t ht
      by_contra! hh
      have H := hlt t ht
      simp only [q, clip, max_eq_left hh, lt_self_iff_false] at H
  · exact hlocal (Subset.rfl) hs

end OddZetaFour.G46.Analysis
