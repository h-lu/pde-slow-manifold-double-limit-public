module
public import Solution.FixedChart.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One family at the required radius and on a larger neighborhood
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : FoldManifolds.E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H H₀ T : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ U c₀ : ℝ}
variable {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw} {E C₀ : ℝ}


variable {η : ℝ}

structure BandInput (p : Data) (l : ℕ) (K b C M H c C₀ η : ℝ) (κ : ℕ → Critical) : Prop where
  force : ForceJets p l K b C M
  tests : Sections p
  reaction : Admissible p.R
  pos : 0 < C₀
  first : 1 ≤ p.B
  tolerance : 0 < η
  bands : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
    CostBand {p with r := ρ} l b C M H c C₀ η e
  family : CriticalInput p K κ

namespace ChartPlan
variable (q : ChartPlan p C₀) (h : BandInput p l K b C M H₀ c C₀ η κ)
include h

theorem fixed_for :
    ∃ δ > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E,
      ∀ raw E', E' ∈ Ioc 0 E →
      FixedCharts {p with r := r} l K b C M H₀ q.c q.M c δ (q.family r E' κ raw) := by
  obtain ⟨δ,hδ,hd⟩ := q.tested h.force h.tests h.first h.pos h.tolerance h.bands
  obtain ⟨d,_,R,_,hr⟩ := h.tests.root_stability h.force.order h.force.length h.force.alg
  have hk := h.family
  unfold CriticalInput at hk
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd,radius_double.eventually hd,hk,radius_double.eventually hk,
    radius_double.eventually hr] with r hr hr' hk hk' hs
  obtain ⟨E₁,h₁,u⟩ := hr
  obtain ⟨E₂,h₂,v⟩ := hr'
  refine ⟨min E₁ E₂,⟨lt_min h₁.1 h₂.1,(min_le_left _ _).trans h₁.2⟩,fun raw E hE => ?_⟩
  let S := q.family r E κ raw
  have hu := hE.2.trans (min_le_left _ _)
  have hv := hE.2.trans (min_le_right _ _)
  have h₀ : E ∈ Ioo 0 (1/16) := ⟨hE.1,(hu.trans h₁.2).trans_lt q.small.2⟩
  have hu' := hk S rfl h₀
  have hv' := hk' S rfl h₀
  refine ⟨⟨u κ hu'.entrances raw E ⟨hE.1,hu⟩,d,R,RootStability.reduce hs⟩,?_,hu',hv'⟩
  rw [q.family_resize r (2*r)]
  exact ⟨v κ hv'.entrances raw E ⟨hE.1,hv⟩,d,R,hs⟩

theorem fixed_ready :
    ∃ δ > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E,
      ∀ raw E', E' ∈ Ioc 0 E →
      FixedEntrance {p with r := r} l K b C M H₀ q.c q.M c δ (q.family r E' κ raw) := by
  obtain ⟨δ,hδ,hk⟩ := q.fixed_for h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hk] with r h₀
  obtain ⟨E,hE,hh⟩ := h₀
  have hv := hh (fun _ _ => ⟨0,0,0⟩) E ⟨hE.1,le_rfl⟩
  obtain ⟨L,hL,hg⟩ := hv.entry h.first (q.band_origin hv hE.2)
  obtain ⟨d,hd,h₁⟩ := short_parameter (hg.and
    (Ioc_mem_nhdsGT hE.1 : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 E))
  have hd' := (h₁ d ⟨hd.1,le_rfl⟩).2.2
  exact ⟨d,⟨hd.1,hd'.trans hE.2⟩,fun raw E' he =>
    ⟨hh raw _ ⟨he.1,he.2.trans hd'⟩,L,hL,fun _ hu => (h₁ _ ⟨hu.1,hu.2.trans he.2⟩).1⟩⟩

end ChartPlan


end FoldManifolds

