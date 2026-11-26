import OddZetaFour.G46.Analysis.FastTransAtanSound
import OddZetaFour.G46.Analysis.PhaseEndpoints
import OddZetaFour.G46.Analysis.PanelCoverage

/-! Real interpretation of the signed endpoint sum. -/

noncomputable section
namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open OddZetaSix.B40a.Cert (primReal)
open private phasePrimitive phaseEnds scaleSq from OddZetaFour.G46.Certificate.Analytic.FastGeometry

private theorem curveUnit_pos : 0 < curveUnit := by decide

variable {t : FastTrans}
variable (hlog : ∀ {a : Bounds} {x : ℝ}, Encloses a x → 0 < a.lo → Encloses (t.log a) (Real.log x))

private def primitiveGuard (x y : ℤ) : Bool :=
  decide ((x = 0 ∧ y = 0) ∨ 0 < (Bounds.ofRatio (x*x+y*y) scaleSq).lo)

private def endpointGuard (p : IntPoint) : Bool :=
  decide (0 ≤ p.y) && phaseEnds.all (fun e => primitiveGuard (p.x+e.1) p.y)

include hlog

private theorem phasePrimitive_encloses (ht : t.check = true)
    (x y : ℤ) (hy : 0 ≤ y) (hguard : primitiveGuard x y = true) :
    Encloses (phasePrimitive t x y)
      (primReal ((x:ℝ)/curveUnit) ((y:ℝ)/curveUnit)) := by
  let X := (x:ℝ)/curveUnit
  let Y := (y:ℝ)/curveUnit
  by_cases hz : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := hz
    simp [phasePrimitive,primReal,Encloses,Bounds.point]
  have hp : 0 < (Bounds.ofRatio (x*x+y*y) scaleSq).lo :=
    (of_decide_eq_true hguard).resolve_left hz
  have hs : 0 < scaleSq := pow_pos curveUnit_pos _
  have hv : (0:ℝ) < curveUnit := by exact_mod_cast curveUnit_pos
  have he : (↑(x*x+y*y):ℝ)/scaleSq = X*X+Y*Y := by
    unfold scaleSq X Y
    push_cast
    field_simp [hv.ne'] <;> ring
  have hr := encloses_ofRatio (x*x+y*y) scaleSq hs
  rw [he] at hr
  have hl := ((hlog hr hp).divInt (by decide : (0:ℤ)<2)).sub (encloses_ofInt 1)
  have hbase := (encloses_ofRatio x curveUnit curveUnit_pos).mul hl
  unfold phasePrimitive
  rw [ite_eq_right hz]
  split_ifs with h
  · subst y
    convert hbase using 1
    unfold X Y primReal
    push_cast
    ring
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h)
    have hArg : (x:ℝ)/y = X/Y := by
      unfold X Y
      have hY : (0:ℝ) < y := by exact_mod_cast hy'
      field_simp [hv.ne',hY.ne']
    have har := (encloses_ofRatio x y hy').fastAtan ht
    rw [hArg] at har
    have H := hbase.add ((encloses_ofRatio y curveUnit curveUnit_pos).mul har)
    have hY : Y ≠ 0 := (div_pos (by exact_mod_cast hy') hv).ne'
    convert H using 1
    unfold primReal
    rw [ite_eq_right hY]
    push_cast
    ring

private theorem phase_fold_encloses (ht : t.check = true) (p : IntPoint)
    (hy : 0 ≤ p.y) (s : List (ℤ × ℤ))
    (hs : ∀ e ∈ s, primitiveGuard (p.x+e.1) p.y = true)
    {B : Bounds} {b : ℝ} (hb : Encloses B b) :
    Encloses (s.foldl (fun a e =>
      a+(phasePrimitive t (p.x+e.1) p.y).scale e.2) B)
      (b+(s.map (fun e => (e.2:ℝ)*
        primReal (pointRealX p+(e.1:ℝ)/curveUnit) (pointRealY p))).sum) := by
  induction s generalizing B b with
  | nil => simpa using hb
  | cons e s ih =>
    rw [List.foldl_cons,List.map_cons,List.sum_cons,←add_assoc]
    have h := (phasePrimitive_encloses hlog ht (p.x+e.1) p.y hy
      (hs e (List.mem_cons_self ..))).scale e.2
    apply ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    apply hb.add
    simpa only [pointRealX,pointRealY,mul_comm (e.2:ℝ),Int.cast_add,add_div] using h

theorem fastPhaseEndpoint_sound (ht : t.check = true) (p : IntPoint)
    (h : endpointGuard p = true) :
    phase (pointComplex p) ≤ (fastPhaseEndpoint t p:ℝ)/unit := by
  have h' := Bool.and_eq_true_iff.mp h
  have hy : 0 ≤ p.y := of_decide_eq_true h'.1
  have hyR : 0 ≤ pointRealY p := div_nonneg (by exact_mod_cast hy)
    (by exact_mod_cast curveUnit_pos.le)
  rw [phase_of_im_nonneg _ hyR,pointComplex_re,pointComplex_im,phaseReal_endpoints]
  have hc := (fastTrans_encloses_pi ht).mul (encloses_ofRatio (-2*p.y) curveUnit curveUnit_pos)
  have hc' : Encloses (t.pi*Bounds.ofRatio (-2*p.y) curveUnit) (-2*pointRealY p*Real.pi) := by
    convert hc using 1
    unfold pointRealY
    push_cast
    ring
  have H := phase_fold_encloses hlog ht p hy phaseEnds (List.all_eq_true.mp h'.2) hc'
  apply (le_div_iff₀ unit_pos).2
  rw [mul_comm]
  exact H.2

theorem checked_phase_endpoint (ht : t.check = true)
    {p : IntPoint} {cs : List FastCircle} {cap : ℤ} (h : checkEndpointUpper t cs p cap = true) :
    phase (pointComplex p) ≤ (fastPhaseEndpoint t p:ℝ)/unit := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  apply fastPhaseEndpoint_sound hlog ht p
  apply Bool.and_eq_true_iff.mpr
  refine ⟨ha,List.all_eq_true.mpr ?_⟩
  intro e he
  have hs : 0 < scaleSq := pow_pos curveUnit_pos _
  have H : (p.x+e.1)^2+p.y^2 = 0 ∨ scaleSq ≤ ((p.x+e.1)^2+p.y^2)*unit :=
    of_decide_eq_true (List.all_eq_true.mp hb e he)
  unfold primitiveGuard
  apply decide_eq_true
  rcases H with h0|h1
  · left
    constructor <;> nlinarith [sq_nonneg (p.x+e.1),sq_nonneg p.y]
  · right
    apply lt_of_lt_of_le (by decide : (0:ℤ)<1)
    apply (Int.le_ediv_iff_mul_le hs).2
    simpa only [Bounds.ofRatio,pow_two,one_mul] using h1

end OddZetaFour.G46.Analysis
