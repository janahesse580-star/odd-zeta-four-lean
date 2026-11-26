import OddZetaFour.G46.Analysis.PanelChord
import OddZetaFour.G46.Analysis.PanelCoverage

/-! The indexed integer checks, given endpoint and curvature soundness,
bound one continuous field on every compact edge. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Set Certificate.Analytic

theorem checked_field_on_edges {trans : FastTrans} {knots : List IntPoint}
    {ends : List EndpointRow} {circles : List FastCircle} {panels : List IndexedPanel}
    {cap : ℤ} (hc : IndexedGeometryChecked trans knots ends circles panels cap)
    (field : ℂ → ℝ)
    (hEndpoint : ∀ e ∈ ends, field (pointComplex e.point) ≤ (e.upper:ℝ)/unit)
    (hCurvature : ∀ l r lower, l∈ends → r∈ends → checkSecond circles l.point r.point lower = true →
      ConvexOn ℝ (Icc 0 1) (fun t =>
        field (segment (pointComplex l.point) (pointComplex r.point) t) +
          max 0 (-(lower:ℝ))/(unit:ℝ)*t^2/2))
    {k : ℕ} {a b : IntPoint} (ha : knots[k]?=some a) (hb : knots[k+1]?=some b)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    field (segment (pointComplex a) (pointComplex b) t) ≤ (cap:ℝ)/unit := by
  apply segment_partition_bound hc field _ ha hb ht
  intro p hp l r hl hr u hu
  obtain ⟨a',b',l',r',_,_,hl',hr',_,_,hsecond,hcap⟩ :=
    checked_panel_cells (List.all_eq_true.mp hc.panelsChecked p hp)
  rw [hl', Option.some.injEq] at hl
  rw [hr', Option.some.injEq] at hr
  subst l'
  subst r'
  have mem {i : ℕ} {e : EndpointRow} (he : ends[i]?=some e) : e ∈ ends := by
    obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp he
    exact heq ▸ List.getElem_mem hi
  apply checked_parabola_bound (f:=fun t=>field (segment (pointComplex l.point) (pointComplex r.point) t))
    l.upper r.upper p.lower cap _ _ (hCurvature l r p.lower (mem hl') (mem hr') hsecond) hcap hu
  · simpa [segment] using hEndpoint l (mem hl')
  · simpa [segment] using hEndpoint r (mem hr')

end OddZetaFour.G46.Analysis
