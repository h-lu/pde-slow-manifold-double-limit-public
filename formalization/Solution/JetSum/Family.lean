module
public import Solution.JetSum.Costs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The common construction envelope with one exponent for all ranks
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H N R c C₀ : ℝ} {S : Family}

structure AnalyticCharts (p : Data) (l : ℕ) (K b C M a W c : ℝ) (S : Family) : Prop extends
    ComparedCharts p a W c S where
  force : ForceJets p l K b C M
  strips : ∀ e ∈ Ioc 0 S.ε₀,
    TailWindow p l b C M e (strongStep p l b C) (Real.exp (c/e)) (Real.exp (S.C₀/e)) ∧
    ∀ n, WideSteps p n e (S.m e n)

namespace AnalyticCharts
variable {a W : ℝ} (q : AnalyticCharts p l K b C M a W c S)
include q

theorem plan (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    JetPlan p l n K b C M e (strongStep p l b C) (Real.exp (c/e)) (Real.exp (c/e)) S :=
  ⟨q.force,(q.strips _ he).1.gate,(Real.exp_pos _).le,(q.through _ he n).1,(q.strips _ he).2 n⟩

theorem tail (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) : TailBounds p n e (Real.exp (S.C₀/e)) (S.m e n) := by
  have ht := (q.strips _ he).1
  exact (q.plan he n).tail ht.first ht.values ht.jets

theorem envelope : Envelope p S := by
  refine ⟨q.exponent,W,q.mpos,fun e he => ⟨(q.start _ he).1,fun n => ?_⟩⟩
  have hg := (q.start e he).2.2 n
  exact ⟨hg.2.2,hg.1.steps,q.tail he n,(q.through _ he n).2⟩

end AnalyticCharts

theorem ChartPlan.analytic (q : ChartPlan p C₀)
    (h : ForceJets p l K b C M) (hs : Sections p) (hc : mixedExponent p l b C ≤ c)
    (hC : 400*c ≤ C₀) (hb : 1 ≤ p.B) (hB : (10*C₀+1)/deltaH p ≤ p.B) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E, ∀ κ : ℕ → Critical,
      (∀ n, EntranceData {p with r := r} n (κ n)) → ∀ raw E', E' ∈ Ioc 0 E →
      AnalyticCharts {p with r := r} l K b C M q.c q.M c (q.family r E' κ raw) := by
  filter_upwards [q.comparison h hs hc hC hb hB,stable_radius p l b C M] with r hr hg
  let a := {p with r := r}
  obtain ⟨E,hE,hh⟩ := hr
  have hc' : mixedExponent a l b C ≤ c := by rw [mixedExponent_resize]; exact hc
  obtain ⟨E',hE',ht⟩ := short_parameter (((h.resize r).tail_window hc' hC hb hB hg.1 hg.2).and
    (Ioc_mem_nhdsGT hE.1 : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 E))
  have he := (ht E' ⟨hE'.1,le_rfl⟩).2.2
  refine ⟨E',⟨hE'.1,he.trans hE.2⟩,fun κ hk raw d hd =>
    ⟨hh κ hk raw d ⟨hd.1,hd.2.trans he⟩,h.resize r,fun e he' => ?_⟩⟩
  obtain ⟨hw,hw'⟩ := ht e ⟨he'.1,he'.2.trans hd.2⟩
  refine ⟨hw,fun n => ?_⟩
  have hf := (q.charts e ⟨hw'.1,hw'.2.trans hE.2⟩ r n _ (hk n)).construction.1
  exact hw.gate.wide (h.resize r).toCutDomain (f := initFrame a n e (q.A e) (κ n)) hf

end FoldManifolds

