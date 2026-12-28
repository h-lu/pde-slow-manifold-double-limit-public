module
public import Solution.Traverse.Models
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local quantifiers for the uniform construction with both critical graph tests
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K B r R c C δ t : ℝ} {d : FrozenPlan p K}
  {h : BranchPlan d} {κ : ℕ → Critical} {S : Family} {n : ℕ} {w : W}

structure PassageSelection (p : Data) (S : Family) : Prop where
  selection : Selection p S
  local_graph : ∃ c > 0, ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ n,
    LocalPassage p n e c (S.m e n) ∧ EntryGraph p n e C (S.crit n) (S.m e n)
  fixed : ∀ e ∈ Ioc 0 S.ε₀, FixedParameter p S e

theorem PassageSelection.partA (h : PassageSelection p S)
    (hi : InitialStrip p S) (ht : Tracking p S) : PartA p S :=
  ⟨h.selection,hi,ht,h.local_graph,h.fixed⟩

theorem local_result_of_models {P : Data → Family → Prop}
    (hP : ∀ p : Data, p.B = 0 → p.r = 0 → ∀ q : PreparedModel p, q.branch.A ≤ q.block.Y →
      ∃ C₀ > 0, ∀ᶠ B in atTop, 1 ≤ B ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
        ∃ S : Family, S.C₀ = C₀ ∧ P {p with B := B, r := r} S) : LocalResult P := by
  intro h L hh hL R hR χ hχ
  filter_upwards [prepared_models hh hL hR hχ] with D hD
  filter_upwards [hD] with s hs
  obtain ⟨q,hq⟩ := hs
  exact hP _ rfl rfl q hq

theorem local_passage_selection : LocalResult PassageSelection := by
  refine local_result_of_models fun p _ _ q hq => ?_
  refine ⟨400*q.cost,mul_pos (by norm_num) q.positive,?_⟩
  filter_upwards [q.local_plan le_rfl] with B hB
  obtain ⟨h₁,h₂,⟨u⟩⟩ := hB
  obtain ⟨_,_,hu⟩ := u.stopped_for h₂
  refine ⟨h₁,?_⟩
  filter_upwards [hu,Ioc_mem_nhdsGT q.series.radius] with r hr hr'
  obtain ⟨E,hE,hh⟩ := hr
  obtain ⟨g,hg⟩ := hh (fun _ _ => ⟨0,0,0⟩) E ⟨hE.1,le_rfl⟩
  have hy := hg.passage
  refine ⟨stoppedFamily {p with B := B, r := r} (u.family r E q.κ (fun _ _ => ⟨0,0,0⟩)) g,
    rfl,⟨?_,hy.selection.2⟩,hy.local_graph,hy.fixed⟩
  exact q.series.local_core hq B hr' rfl hg.small

end FoldManifolds
