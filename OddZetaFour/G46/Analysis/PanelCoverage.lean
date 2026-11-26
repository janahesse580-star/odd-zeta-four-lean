import OddZetaFour.G46.Certificate.Analytic.IndexedGeometry
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Batteries.Tactic.OpenPrivate

/-! The integer panel indices cover the full piecewise linear contour.
The proof uses the checked partition and exact affine point equations. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Set Certificate.Analytic

open private checkRawPartition from OddZetaFour.G46.Certificate.Analytic.IndexedGeometry

def pointRealX (p : IntPoint) : ℝ := (p.x : ℝ)/curveUnit
def pointRealY (p : IntPoint) : ℝ := (p.y : ℝ)/curveUnit

def pointComplex (p : IntPoint) : ℂ := ⟨pointRealX p, pointRealY p⟩

def segment (a b : ℂ) (t : ℝ) : ℂ := (1-t) • a + t • b

@[simp] theorem pointComplex_re (p : IntPoint) : (pointComplex p).re = pointRealX p := rfl
@[simp] theorem pointComplex_im (p : IntPoint) : (pointComplex p).im = pointRealY p := rfl

theorem dyadic_point_complex {p a b : IntPoint} {n d : ℤ}
    (h : checkDyadicPoint p a b n d = true) :
    0 < d ∧ ((n:ℝ)/d) ∈ Icc 0 1 ∧
      pointComplex p = segment (pointComplex a) (pointComplex b) ((n:ℝ)/d) := by
  obtain ⟨hd,hn,hnd,hx,hy⟩ := of_decide_eq_true h
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hn' : (0:ℝ)≤n := by exact_mod_cast hn
  refine ⟨hd,⟨div_nonneg hn' hd'.le, (div_le_one hd').mpr (by exact_mod_cast hnd)⟩,?_⟩
  have hU : (curveUnit:ℝ) ≠ 0 := by norm_num [curveUnit]
  have hx' : (p.x:ℝ)*d = (a.x:ℝ)*((d:ℝ)-n)+(b.x:ℝ)*n := by exact_mod_cast hx
  have hy' : (p.y:ℝ)*d = (a.y:ℝ)*((d:ℝ)-n)+(b.y:ℝ)*n := by exact_mod_cast hy
  apply Complex.ext
  · simp only [pointComplex_re,segment,Complex.add_re,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    unfold pointRealX
    field_simp [hU,hd'.ne']
    linear_combination hx'
  · simp only [pointComplex_im,segment,Complex.add_im,Complex.real_smul,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    unfold pointRealY
    field_simp [hU,hd'.ne']
    linear_combination hy'

private theorem segment_assoc (a b : ℂ) (l r t : ℝ) :
    segment (segment a b l) (segment a b r) t = segment a b ((1-t)*l+t*r) := by
  simp only [segment, smul_add, smul_smul]
  rw [add_add_add_comm,←add_smul,←add_smul]
  congr 2
  ring

private theorem partition_cover_aux (panels : List IndexedPanel) {edge last : ℕ}
    {n d : ℤ} (hd : 0<d)
    (h : checkRawPartition edge last n d panels=true) {k : ℕ}
    (hlo : edge ≤ k) (hhi : k < last) {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hstart : k=edge → ((n:ℝ)/d) ≤ t) :
    ∃ p∈panels, p.edge=k ∧
      ((p.leftNum:ℝ)/p.leftDen) ≤ t ∧ t ≤ (p.rightNum:ℝ)/p.rightDen := by
  induction panels generalizing edge n d with
  | nil =>
    obtain ⟨he,_⟩ := (of_decide_eq_true h : edge=last ∧ n=0)
    omega
  | cons p ps ih =>
    simp only [checkRawPartition,Bool.and_eq_true] at h
    obtain ⟨hp,hpEq,hpl,hpr,hpLt,hpr1⟩ := of_decide_eq_true h.1
    have hplR : (0:ℝ)<p.leftDen := by exact_mod_cast hpl
    have hprR : (0:ℝ)<p.rightDen := by exact_mod_cast hpr
    have heq : ((p.leftNum:ℝ)/p.leftDen) = ((n:ℝ)/d) := by
      apply (div_eq_div_iff hplR.ne' (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0)).mpr
      exact_mod_cast hpEq.symm
    by_cases hsame : k=edge
    · by_cases hright : t ≤ (p.rightNum:ℝ)/p.rightDen
      · exact ⟨p,List.mem_cons_self,hp.trans hsame.symm,heq ▸ hstart hsame,hright⟩
      have hne : p.rightNum ≠ p.rightDen := by
        intro he
        apply hright
        rw [he,div_self hprR.ne']
        exact ht.2
      have h' := ih hpr (by simpa only [hne,if_false] using h.2) hlo
        (fun _ => le_of_not_ge hright)
      obtain ⟨v,hv,hk,hlt,hrt⟩ := h'
      exact ⟨v,List.mem_cons_of_mem _ hv,hk,hlt,hrt⟩
    · by_cases hend : p.rightNum = p.rightDen
      · have h' := ih (edge:=edge+1) (n:=0) (d:=1) (by decide)
          (by simpa only [hend,if_true] using h.2) (by omega)
          (fun _ => by simpa using ht.1)
        obtain ⟨v,hv,hk,hlt,hrt⟩ := h'
        exact ⟨v,List.mem_cons_of_mem _ hv,hk,hlt,hrt⟩
      · have h' := ih hpr (by simpa only [hend,if_false] using h.2) hlo
          (fun he => (hsame he).elim)
        obtain ⟨v,hv,hk,hlt,hrt⟩ := h'
        exact ⟨v,List.mem_cons_of_mem _ hv,hk,hlt,hrt⟩

theorem checked_partition_cover {trans : FastTrans} {knots : List IntPoint}
    {ends : List EndpointRow} {circles : List FastCircle} {panels : List IndexedPanel}
    {cap : ℤ} (hc : IndexedGeometryChecked trans knots ends circles panels cap)
    {k : ℕ} (hk : k+1 < knots.length) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ p∈panels, p.edge=k ∧
      ((p.leftNum:ℝ)/p.leftDen) ≤ t ∧ t ≤ (p.rightNum:ℝ)/p.rightDen := by
  have h := hc.coverage
  simp only [checkIndexedCoverage,Bool.and_eq_true] at h
  exact partition_cover_aux panels (by decide : (0:ℤ)<1) h.2 (Nat.zero_le _)
    (by omega) ht (fun _ => by simpa using ht.1)

theorem checked_panel_cells {knots : List IntPoint} {ends : List EndpointRow}
    {circles : List FastCircle} {cap : ℤ} {p : IndexedPanel}
    (h : checkIndexedPanel knots ends circles cap p = true) :
    ∃ a b l r, knots[p.edge]?=some a ∧ knots[p.edge+1]?=some b ∧
      ends[p.leftIndex]?=some l ∧ ends[p.rightIndex]?=some r ∧
      checkDyadicPoint l.point a b p.leftNum p.leftDen = true ∧
      checkDyadicPoint r.point a b p.rightNum p.rightDen = true ∧
      checkSecond circles l.point r.point p.lower = true ∧
      checkBoundedPanel l.upper r.upper p.lower cap = true := by
  cases ha : knots[p.edge]? <;> cases hb : knots[p.edge+1]? <;>
    cases hl : ends[p.leftIndex]? <;> cases hr : ends[p.rightIndex]? <;>
    simp_all only [checkIndexedPanel,Bool.and_eq_true,Bool.false_eq_true]
  rename_i a b l r
  exact ⟨a,b,l,r,rfl,rfl,rfl,rfl,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem segment_partition_bound {trans : FastTrans} {knots : List IntPoint}
    {ends : List EndpointRow} {circles : List FastCircle} {panels : List IndexedPanel}
    {cap : ℤ} (hc : IndexedGeometryChecked trans knots ends circles panels cap)
    (field : ℂ → ℝ)
    (hpanel : ∀ p∈panels, ∀ l r, ends[p.leftIndex]?=some l → ends[p.rightIndex]?=some r →
      ∀ u∈Icc (0:ℝ) 1, field (segment (pointComplex l.point) (pointComplex r.point) u) ≤ (cap:ℝ)/unit)
    {k : ℕ} {a b : IntPoint} (ha : knots[k]?=some a) (hb : knots[k+1]?=some b)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    field (segment (pointComplex a) (pointComplex b) t) ≤ (cap:ℝ)/unit := by
  have hk : k+1 < knots.length := List.getElem?_eq_some_iff.mp hb |>.1
  obtain ⟨p,hp,hpk,hlt,hrt⟩ := checked_partition_cover hc hk ht
  obtain ⟨a',b',l,r,ha',hb',hl,hr,hLp,hRp,_,_⟩ :=
    checked_panel_cells (List.all_eq_true.mp hc.panelsChecked p hp)
  rw [hpk,ha] at ha'
  rw [hpk,hb] at hb'
  injection ha' with ha'
  injection hb' with hb'
  subst a'
  subst b'
  have HL := (dyadic_point_complex hLp).2.2
  have HR := (dyadic_point_complex hRp).2.2
  let L : ℝ := (p.leftNum:ℝ)/p.leftDen
  let R : ℝ := (p.rightNum:ℝ)/p.rightDen
  by_cases he : L=R
  · have hEq : t=L := le_antisymm (he ▸ hrt) hlt
    rw [hEq,←HL]
    simpa [segment] using hpanel p hp l r hl hr 0 (by norm_num)
  · have hpos : 0<R-L := sub_pos.mpr ((hlt.trans hrt).lt_of_ne he)
    let s := (t-L)/(R-L)
    have hs : s∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hlt) hpos.le,(div_le_one hpos).mpr (by linarith only [hrt])⟩
    have h : (1-s)*L+s*R=t := by
      have H : s*(R-L)=t-L := div_mul_cancel₀ _ hpos.ne'
      linarith only [H]
    have H := hpanel p hp l r hl hr s hs
    rw [HL,HR,segment_assoc] at H
    change field (segment (pointComplex a) (pointComplex b) ((1-s)*L+s*R)) ≤ _ at H
    rwa [h] at H

end OddZetaFour.G46.Analysis
