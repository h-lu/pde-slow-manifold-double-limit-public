module
public import Solution.Exit.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single family for both sections, with true physical stop times
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e c t u K b C M H N E₀ δ a T : ℝ} {f : Chart}
  {m : Frame} {S : Family} {x : D} {v w : W} {τ : W → ℝ}

variable {d L : ℝ}

structure PassageFamily (p : Data) (K : ℝ) (S : Family) : Prop where
  selection : SectionSelection p K S
  local_graph : ∃ c > 0, ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ n,
    LocalPassage p n e c (S.m e n) ∧ EntryGraph p n e C (S.crit n) (S.m e n)
  fixed : ∀ e ∈ Ioc 0 S.ε₀, FixedParameter p S e

theorem PassageFamily.sectionA (q : PassageFamily p K S) (hi : InitialStrip p S)
    (ht : Tracking p S) : SectionA p K S :=
  ⟨q.selection,hi,ht,q.local_graph,q.fixed⟩

theorem PassageFamily.partA (q : PassageFamily p K S) (hs : Core p S)
    (hi : InitialStrip p S) (ht : Tracking p S) : PartA p S :=
  ⟨⟨hs,q.selection.2⟩,hi,ht,q.local_graph,q.fixed⟩

theorem EntranceCharts.complete (q : EntranceCharts p l K b C M a T d δ S)
    (hc : 0 < c)
    (hu : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, Traverses p n e c (S.m e n).ψ)
    (hz : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, ∀ t ∈ Icc 0 (S.endA e),
      (S.m e n).ψ (par t 0) = pt (flat (S.A e t)) (flat (clock p e t))) :
    ∃ g, PassageFamily p K (stoppedFamily p S g) := by
  obtain ⟨L,hL,hg⟩ := q.graphs
  choose! g hG using fun e he n => stopped_entrance (m := S.m e n) (hg e he n) (hu e he n)
  let Y := stoppedFamily p S g
  have hp (e : ℝ) (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
      LocalPassage p n e c (Y.m e n) := q.local_passage he hc (hu e he n) (g e n)
  refine ⟨g,⟨q.core,stopped_envelope q.envelope g,a,q.cpos,fun e he => ?_⟩,
    ⟨c,hc,L,hL,fun e he n => ⟨hp e he n,hG e he n⟩⟩,fun e he =>
      q.fixed he hc (fun _ => rfl) (hp e he)⟩
  have h₀ := (q.start e he).2.1
  exact ⟨h₀,fun n => ⟨(hp e he n).anchor q.root.radius
    ⟨h₀.2.2.2.2.1.le,h₀.2.2.2.2.2.1.le⟩ h₀.2.2.2.1 (hz _ he n),
    stopped_construction ((q.start _ he).2.2 n).1.construction (g e n)⟩⟩

theorem ChartPlan.stopped {r E C₀ : ℝ} {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw}
    (q : ChartPlan p C₀)
    (hq : EntranceCharts {p with r := r} l K b C M q.c q.M d δ (q.family r E κ raw))
    (hE : E ≤ q.E) (hc : 0 < c)
    (hu : ∀ e ∈ Ioc 0 E, ∀ n,
      Traverses {p with r := r} n e c ((q.family r E κ raw).m e n).ψ) :
    ∃ g, PassageFamily {p with r := r} K
      (stoppedFamily {p with r := r} (q.family r E κ raw) g) := by
  refine hq.complete hc hu ?_
  intro e he n t ht
  have h₀ := q.anchor _ ⟨he.1,he.2.trans hE⟩
  exact q.axis_chart hq.toStableCharts hE he n ⟨ht.1,ht.2.trans h₀.larger.1.le⟩


end FoldManifolds

