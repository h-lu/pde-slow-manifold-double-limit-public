module
public import Solution.Selection.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive finite-order windows for fixed sections, common fluctuation radii and charts
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l : ℕ} {K h : ℝ} {w : Windows}

/-- A single graph box and the homogeneous passages precede the choice of rank. -/
def SectionCharts (p : Data) (K : ℝ) :=
  ∃ C₀ > 0, ∃ q : ChartPlan p C₀, q.enlargement K ∧
    ∃ d, ∃ Y > 0, FieldMargins p K Y d ∧ ∃ k : ℕ → Critical,
      ∀ᶠ r in 𝓝[>] (0:ℝ), let a := {p with r := r}
        (∀ n, SectionSingular a Y n d (k n)) ∧
        ∀ e ∈ Ioc 0 q.E, Homogeneous a e q.c (past a e) (q.endA e) (q.A e) ∧
          ∀ n, BuiltChart a n e (Real.exp (C₀/e)) q.M (k n) (q.A e)
            (chartFrame a n e (q.A e) (k n))

theorem StepSupply.section_charts (hs : StepSupply p l K) (hB : 1 ≤ p.B)
    (hsec : Sections p) (hr : Admissible p.R) (hm : SectionMargins p K) :
    SectionCharts p K := by
  obtain ⟨C₀,hC,q,hq⟩ := hs.plan hB hsec hr hm
  obtain ⟨_,_,h,_⟩ := hs
  obtain ⟨d,Y,hY,hf,r₀,h₀,k,hk⟩ := hsec.singular h.order h.length h.alg hr
  refine ⟨C₀,hC,q,hq,d,Y,hY,hf,k,?_⟩
  filter_upwards [Ioc_mem_nhdsGT h₀] with r hr'
  exact ⟨hk _ hr',fun e he => ⟨(q.anchor e he).prepared,fun n =>
    q.charts e he r n _ (hk _ hr' n).1.data⟩⟩

theorem refine_chart_windows (hh : 1/2 < h) (hl : h ≤ l) (hl' : 3 ≤ l+1)
    (hK : 1 ≤ K) (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a K)
    (hw : Positive w) :
    ∃ w' : Windows, Positive w' ∧ ∀ p : Data, p.h = h → p.L = Real.pi →
      Admissible p.R → Fits p (l+1) w' → Fits p (l+1) w ∧ Sections p ∧
        CutRange p ∧ SectionMargins p K ∧ StepSupply p l K ∧ SectionCharts p K := by
  obtain ⟨w',hw',hs⟩ := refine_step_windows hh hl hl' hK ha hw
  refine ⟨w',hw',fun a h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨hf,hsec,hc,hm,h⟩ := hs a h₁ h₂ h₃ h₄
  exact ⟨hf,hsec,hc,hm,h,h.section_charts hf.2.1 hsec h₃ hm⟩

theorem chart_windows (hh : 1/2 < h) (hK : 1 ≤ K)
    (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a K)
    (hw : Positive w) :
    ∃ l : ℕ, 3 ≤ l+1 ∧ ∃ w' : Windows, Positive w' ∧
      (∀ R, Admissible R → ∃ b D, Budget (l+1) b D R) ∧
      (∀ a : Data, a.h = h → a.L = Real.pi → Admissible a.R → Fits a (l+1) w' →
        Fits a (l+1) w ∧ Sections a ∧ CutRange a ∧ SectionMargins a K ∧
          StepSupply a l K ∧ SectionCharts a K) ∧
      ∃ b ρ B U P₀, Rich (l+1) U ∧ Shared h b ρ B U P₀ ∧
        (∀ R ∈ U, Fits (P₀ R) (l+1) w' ∧ SectionCharts (P₀ R) K) ∧
        quadratic 0 ∈ U ∧ quadratic 2 ∈ U := by
  obtain ⟨j,hj⟩ := exists_nat_gt h
  let l := j+2
  have hl : h ≤ l := hj.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hl' : 3 ≤ l+1 := by unfold l; omega
  obtain ⟨w',hw',hs⟩ := refine_chart_windows hh hl hl' hK ha hw
  obtain ⟨b,ρ,B,U,P₀,hU,hp,hf,hm⟩ := simultaneous_fits h (l+1) hw'
  refine ⟨l,hl',w',hw',fun _ hR => hR.budget _,hs,b,ρ,B,U,P₀,hU,hp,fun R hR => ?_,hm⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := hp R hR
  exact ⟨hf R hR,(hs _ h₂ h₃ (by rw [h₁]; exact hU.1 _ hR) (hf R hR)).2.2.2.2.2⟩

end FoldManifolds

