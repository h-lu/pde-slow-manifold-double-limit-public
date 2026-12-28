module
public import Solution.Strip.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One family with the selected reaction, critical data and unshortened sections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : FoldManifolds.E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ c₀ : ℝ}
variable {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw} {E C₀ : ℝ}

variable {B₀ : ℝ}

def chosen (p : Data) (B r : ℝ) := {p with B := B, r := r}

structure Selected (q : PreparedModel p) (B r : ℝ) (S : Family) : Prop where
  series : S.crit = q.κ
  radius : r ∈ Ioc 0 q.R
  charts : ∃ a T δ W g, StoppedCharts (chosen p B r) q.l q.K q.b q.C q.M a T q.cost δ W g ∧
    S = stoppedFamily (chosen p B r) W g
  strip : InitialStrip (chosen p B r) S

namespace Selected
variable {q : PreparedModel p} (h : Selected q B₀ r S)
include h

theorem passage : PassageFamily (chosen p B₀ r) q.K S := by
  obtain ⟨_,_,_,_,_,hu,rfl⟩ := h.charts
  exact hu.passage

theorem domain : ForceJets (chosen p B₀ r) q.l q.K q.b q.C q.M :=
  by obtain ⟨_,_,_,_,_,hu,_⟩ := h.charts; exact hu.force

theorem small : S.ε₀ ∈ Ioo 0 (1/16) := h.passage.selection.1.2.1

theorem local_graph (ha : q.branch.A ≤ q.block.Y) : PassageSelection (chosen p B₀ r) S :=
  ⟨⟨q.series.local_core ha B₀ h.radius h.series h.small,h.passage.selection.2⟩,
    h.passage.local_graph,h.passage.fixed⟩

theorem partA (ha : q.branch.A ≤ q.block.Y) (ht : Tracking (chosen p B₀ r) S) :
    PartA (chosen p B₀ r) S :=
  (h.local_graph ha).partA h.strip ht

end Selected

theorem PreparedModel.selected (q : PreparedModel p)
    {u : ChartPlan {p with B := B₀} C₀}
    (h : PlanInput {p with B := B₀} q.l q.K q.b q.C q.M q.cost C₀ q.κ) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 u.E, ∀ raw E', E' ∈ Ioc 0 E →
      ∃ g, Selected q B₀ z (stoppedFamily (chosen p B₀ z) (u.family z E' q.κ raw) g) := by
  obtain ⟨δ,_,hh⟩ := u.stopped_for h
  filter_upwards [hh,q.strip B₀ u.c,Ioc_mem_nhdsGT q.series.radius] with z hz hs hr
  obtain ⟨E,hE,he⟩ := hz
  obtain ⟨T,hT,ht⟩ := hs
  refine ⟨min E T,⟨lt_min hE.1 hT,(min_le_left _ _).trans hE.2⟩,fun raw E' hE' => ?_⟩
  obtain ⟨g,hg⟩ := he raw E' ⟨hE'.1,hE'.2.trans (min_le_left _ _)⟩
  exact ⟨g,rfl,hr,⟨u.c,u.M,δ,_,g,hg,rfl⟩,
    ht _ _ _ _ _ hg rfl (hE'.2.trans (min_le_right _ _))⟩

theorem local_strip_selection :
    LocalResult (fun p S => PassageSelection p S ∧ InitialStrip p S) := by
  refine local_result_of_models fun p _ _ q hq => ?_
  refine ⟨400*q.cost,mul_pos (by norm_num) q.positive,?_⟩
  filter_upwards [q.local_plan le_rfl] with B hB
  obtain ⟨h₁,h₂,⟨u⟩⟩ := hB
  refine ⟨h₁,?_⟩
  filter_upwards [q.selected (u := u) h₂] with r hr
  obtain ⟨E,hE,hh⟩ := hr
  obtain ⟨g,hg⟩ := hh (fun _ _ => ⟨0,0,0⟩) E ⟨hE.1,le_rfl⟩
  exact ⟨_,rfl,hg.local_graph hq,hg.strip⟩

end FoldManifolds

