module
public import Solution.Starter.Preserve
public import Solution.Selection.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One parameter interval and one family for all starting estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {D₀ R E₀ C₀ : ℝ}

variable {κ : ℕ → Critical} {q : ChartPlan p C₀} {r : ℝ}

def initialCharts (p : Data) (κ : ℕ → Critical) (A : ℝ → ℝ → ℝ) (e : ℝ) (n : ℕ) :=
  extendStart p e (chartFrame p n e (A e) (κ n))

def ChartPlan.family (q : ChartPlan p C₀) (r E : ℝ) (κ : ℕ → Critical) (raw : ℝ → ℕ → Raw) :
    Family where
  ε₀ := E
  C₀ := C₀
  crit := κ
  A := q.A
  endA := q.endA
  m := initialCharts {p with r := r} κ q.A
  raw := raw

structure StartingCharts (p : Data) (c M : ℝ) (S : Family) : Prop where
  small : S.ε₀ ∈ Ioo 0 (1/16)
  cpos : 0 < c
  mpos : 0 < M
  exponent : 0 < S.C₀
  start : ∀ e ∈ Ioc 0 S.ε₀, Separated p S.C₀ e ∧
    Homogeneous p e c (past p e) (S.endA e) (S.A e) ∧
    ∀ n, BuiltChart p n e (Real.exp (S.C₀/e)) M (S.crit n) (S.A e) (S.m e n) ∧
      RegularStart p n e (S.A e) (S.crit n) (S.m e n) ∧
      StarterBounds p S n e (Real.exp (S.C₀/e))

theorem ChartPlan.starting (q : ChartPlan p C₀)
    (h : ForceJets p l K b C M) (hs : Sections p) (hc : mixedExponent p l b C ≤ C₀) :
    ∃ E ∈ Ioc 0 q.E, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ κ : ℕ → Critical, (∀ n, EntranceData {p with r := r} n (κ n)) →
      ∀ raw E', E' ∈ Ioc 0 E → StartingCharts {p with r := r} q.c q.M (q.family r E' κ raw) := by
  obtain ⟨δ,_,hd⟩ := hs.root_domain h.order h.length h.alg
  obtain ⟨E,he,hg⟩ := short_parameter ((h.start_gate hc δ).and
    (Ioc_mem_nhdsGT q.small.1 : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 q.E))
  refine ⟨E,⟨he.1,(hg E ⟨he.1,le_rfl⟩).2.2⟩,?_⟩
  filter_upwards [hd,Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with r hr hr' κ hk raw E' hE
  let a := {p with r := r}
  let S := q.family r E' κ raw
  refine ⟨⟨hE.1,hE.2.trans_lt he.2⟩,q.cpos,q.mpos,h.exponent_pos.trans_le hc,fun e he' => ?_⟩
  obtain ⟨g,hu⟩ := hg e ⟨he'.1,he'.2.trans hE.2⟩
  have ha := q.anchor _ hu
  have hb (n : ℕ) : BuiltChart a n e (Real.exp (C₀/e)) q.M (κ n) (q.A e) (S.m e n) ∧
      RegularStart a n e (q.A e) (κ n) (S.m e n) :=
    (q.charts e hu r n _ (hk n)).extend h.order h.entry hu.1
  have ht : past p e ≤ q.endL e :=
    (past_bounds p h.order e).2.le.trans (ha.prepared.2.2.2.2.1.trans ha.larger.1).le
  have hi : |q.A e (past p e)| ≤ p.d :=
    (ha.range _ (left_mem_Icc.mpr ht)).1.le.trans q.inside.2.le
  exact ⟨q.separation e hu,ha.prepared,fun n => ⟨(hb n).1,(hb n).2,
    RegularStart.bounds (S := S) (fun i => (hb i).2) hk hr (h.resize r) (g.resize r)
      (by change 2*r ≤ 1; linarith [hr'.2]) hi n⟩⟩

theorem ChartPlan.section_starting (q : ChartPlan p C₀)
    (h : ForceJets p l K b C M) (hs : Sections p) (ha : Admissible p.R)
    (hc : mixedExponent p l b C ≤ C₀) :
    ∃ E ∈ Ioc 0 q.E, ∃ κ : ℕ → Critical, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ raw E', E' ∈ Ioc 0 E → let S := q.family r E' κ raw
        SectionCore {p with r := r} K S ∧ StartingCharts {p with r := r} q.c q.M S := by
  obtain ⟨E,hE,hh⟩ := q.starting h hs hc
  obtain ⟨κ,hκ⟩ := hs.section_core h.order h.length h.alg ha
  refine ⟨E,hE,κ,?_⟩
  filter_upwards [hh,hκ] with r hr hk raw E' hE'
  have h₁ := hk (q.family r E' κ raw) rfl ⟨hE'.1,(hE'.2.trans hE.2).trans_lt q.small.2⟩
  refine ⟨h₁,hr κ ?_ raw E' hE'⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,h₂⟩ := h₁
  exact fun n => (h₂ n).1.data


end FoldManifolds
