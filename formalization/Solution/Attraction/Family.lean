module
public import Solution.Attraction.Tracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous passage and tracking for the same constructed charts
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}
variable {w z : W} {X₀ : X} {S : Family} {m : Frame} {ι θ T₀ : ℝ}

variable {E B₀ C₀ : ℝ} {q : PreparedModel p}

theorem Envelope.narrow (h : Envelope p S) (hE : E ≤ S.ε₀) : Envelope p (S.narrow E) := by
  obtain ⟨h₀,H,hH,hh⟩ := h
  exact ⟨h₀,H,hH,fun e he => hh e (Ioc_subset_Ioc_right hE he)⟩

theorem PassageFamily.narrow (h : PassageFamily p K S) (hE : E ∈ Ioc 0 S.ε₀) :
    PassageFamily p K (S.narrow E) := by
  obtain ⟨⟨⟨h₀,he,h₁⟩,h₂,H,hH,h₃⟩,⟨c,hc,D,hD,h₄⟩,h₅⟩ := h
  have hi : Ioc 0 E ⊆ Ioc 0 S.ε₀ := Ioc_subset_Ioc_right hE.2
  exact ⟨⟨⟨h₀,⟨hE.1,hE.2.trans_lt he.2⟩,h₁⟩,h₂.narrow hE.2,H,hH,
    fun e he => h₃ e (hi he)⟩,⟨c,hc,D,hD,fun e he => h₄ e (hi he)⟩,fun e he => h₅ e (hi he)⟩

theorem InitialStrip.narrow (h : InitialStrip p S) (hE : E ≤ S.ε₀) : InitialStrip p (S.narrow E) := by
  intro ha
  obtain ⟨l,hl,hp,a,hs,hh⟩ := h ha
  exact ⟨l,hl,hp,a,hs,fun e he => hh e (Ioc_subset_Ioc_right hE he)⟩

theorem Tracking.narrow (h : Tracking p S) (hE : E ≤ S.ε₀) : Tracking p (S.narrow E) := by
  obtain ⟨D,hD,c,hc,c',hc',r,hr,d,hd,hh⟩ := h
  exact ⟨D,hD,c,hc,c',hc',r,hr,d,hd,fun e he => hh e (Ioc_subset_Ioc_right hE he)⟩

structure Tracked (q : PreparedModel p) (B₀ r : ℝ) (S : Family) : Prop where
  original : ∃ W, Selected q B₀ r W ∧ S.ε₀ ∈ Ioc 0 W.ε₀ ∧ S = W.narrow S.ε₀
  tracking : Tracking (chosen p B₀ r) S

namespace Tracked
variable (h : Tracked q B₀ r S)
include h

theorem passage : PassageFamily (chosen p B₀ r) q.K S := by
  obtain ⟨W,hw,he,hh⟩ := h.original
  exact hh.symm ▸ hw.passage.narrow he

theorem strip : InitialStrip (chosen p B₀ r) S := by
  obtain ⟨W,hw,he,hh⟩ := h.original
  rw [hh]; exact hw.strip.narrow he.2

theorem series : S.crit = q.κ := by
  obtain ⟨W,hw,_,hh⟩ := h.original
  rw [hh]; exact hw.series

theorem radius : r ∈ Ioc 0 q.R := by
  obtain ⟨W,hw,_⟩ := h.original
  exact hw.radius

theorem sectionA : SectionA (chosen p B₀ r) q.K S :=
  h.passage.sectionA h.strip h.tracking

theorem partA (ha : q.branch.A ≤ q.block.Y) : PartA (chosen p B₀ r) S :=
  h.passage.partA (q.series.local_core ha B₀ h.radius h.series h.passage.selection.1.2.1)
    h.strip h.tracking

theorem narrow (hE : E ∈ Ioc 0 S.ε₀) : Tracked q B₀ r (S.narrow E) := by
  obtain ⟨W,hw,he,hh⟩ := h.original
  refine ⟨⟨W,hw,Ioc_subset_Ioc_right he.2 hE,?_⟩,h.tracking.narrow hE.2⟩
  rw [hh]
  rfl

end Tracked

theorem Selected.tracked (h : Selected q B₀ r S) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), Tracked q B₀ r (S.narrow E) := by
  have hh := h.passage.tracking h.domain q.block.tests.sections q.reaction h.radius.1
  filter_upwards [hh,Ioc_mem_nhdsGT h.small.1] with E hE hE' using ⟨⟨S,h,hE',rfl⟩,hE⟩


theorem PreparedModel.tracked (q : PreparedModel p)
    {u : ChartPlan {p with B := B₀} C₀}
    (h : PlanInput {p with B := B₀} q.l q.K q.b q.C q.M q.cost C₀ q.κ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ S, S.C₀ = C₀ ∧ Tracked q B₀ r S := by
  filter_upwards [q.selected (u := u) h] with r hr
  obtain ⟨E,hE,hh⟩ := hr
  obtain ⟨g,hg⟩ := hh (fun _ _ => ⟨0,0,0⟩) E ⟨hE.1,le_rfl⟩
  obtain ⟨D,hD⟩ := hg.tracked.exists
  exact ⟨_,rfl,hD⟩

theorem local_tracked {P : Data → Family → Prop}
    (hP : ∀ {p : Data} {q : PreparedModel p} {B₀ r : ℝ} {S : Family}, Tracked q B₀ r S →
      q.branch.A ≤ q.block.Y → ∀ᶠ E in 𝓝[>] (0:ℝ), P (chosen p B₀ r) (S.narrow E)) :
    LocalResult P := by
  refine local_result_of_models fun p _ _ q hq => ?_
  refine ⟨400*q.cost,mul_pos (by norm_num) q.positive,?_⟩
  filter_upwards [q.local_plan le_rfl] with B hB
  obtain ⟨h₁,h₂,⟨u⟩⟩ := hB
  refine ⟨h₁,?_⟩
  filter_upwards [q.tracked (u := u) h₂] with r hr
  obtain ⟨S,hs,ht⟩ := hr
  obtain ⟨E,hE⟩ := (hP ht hq).exists
  exact ⟨S.narrow E,hs,hE⟩

end FoldManifolds
