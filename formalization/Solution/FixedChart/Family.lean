module
public import Solution.FixedChart.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passage families at fixed rank exponent from the stated finite tests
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

structure FixedStopped (p : Data) (l : ℕ) (K b C M H₀ a T c δ : ℝ) (S : Family)
    (g : ℝ → ℕ → W → W) : Prop extends FixedEntrance p l K b C M H₀ a T c δ S where
  passage : PassageFamily p K (stoppedFamily p S g)
  origin : ∀ e ∈ Ioc 0 S.ε₀, ∀ n,
    (S.m e n).ψ (par 0 0) = pt (flat (ai p e)) (flat p.b)

theorem ChartPlan.fixed_stop (u : ChartPlan p C₀) (h : BandInput p l K b C M H₀ c₀ C₀ η κ) :
    ∃ δ > 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 u.E, ∀ raw E', E' ∈ Ioc 0 E →
      ∃ g, FixedStopped {p with r := z} l K b C M H₀ u.c u.M c₀ δ (u.family z E' κ raw) g := by
  obtain ⟨δ,hδ,hf⟩ := u.fixed_ready h
  obtain ⟨A,V,L,B,hb⟩ := h.tests.sectionBox
  obtain ⟨r,H,d,σ,c,q⟩ := h.force.crossing_control hb h.reaction
  obtain ⟨s,hs⟩ := q.radius
  have h₁ : ∀ᶠ z in 𝓝[>] (0:ℝ), launchCost p l b C*z ≤ s/2 :=
    ((show Continuous (fun z : ℝ => launchCost p l b C*z) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simpa using half_pos hs.pos))).filter_mono
        nhdsWithin_le_nhds
  have h₂ : ∀ᶠ e in 𝓝[>] (0:ℝ), e^10 ≤ c/2 :=
    ((show Continuous (fun e : ℝ => e^10) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simpa using half_pos q.signs.pos))).filter_mono
        nhdsWithin_le_nhds
  have h₃ : ∀ᶠ e in 𝓝[>] (0:ℝ), u.c*e ≤ s/2 :=
    ((show Continuous (fun e : ℝ => u.c*e) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simpa using half_pos hs.pos))).filter_mono
        nhdsWithin_le_nhds
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hf,h₁,Ioc_mem_nhdsGT (show 0 < s/3 by linarith [hs.pos])] with z hq hz hz'
  obtain ⟨E,hE,hh⟩ := hq
  have hr := lt_min hE.1 (lt_min (half_pos q.positive) (half_pos q.jets.entry))
  obtain ⟨P,hP,he⟩ := short_parameter (h₂.and (h₃.and
    (Ioc_mem_nhdsGT hr : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 _)))
  have hPE := (he P ⟨hP.1,le_rfl⟩).2.2.2.trans (min_le_left _ _)
  refine ⟨P,⟨hP.1,hPE.trans hE.2⟩,fun raw E' hE' => ?_⟩
  have hi := hh raw E' ⟨hE'.1,hE'.2.trans hPE⟩
  have hu := (hE'.2.trans hPE).trans hE.2
  have ho := u.band_origin hi.toFixedCharts hu
  have hv (e) (ha : e ∈ Ioc 0 E') (n : ℕ) :
      Traverses {p with r := z} n e (c/2) ((u.family z E' κ raw).m e n).ψ := by
    obtain ⟨h₁',h₂',_,h₃'⟩ := he e ⟨ha.1,ha.2.trans hE'.2⟩
    have ht := le_min_iff.mp (le_min_iff.mp h₃').2
    exact (q.resize z).band_traverses (hs.resize z) (by change 3*z ≤ s; linarith [hz'.2])
      (by rw [launchCost_resize]; exact hz)
      hi.toPricedCharts ha ht.1 h₁' ht.2 h₂' (ho e ha n)
  obtain ⟨g,hg⟩ := u.fixed_stopped hi hu (half_pos q.signs.pos) hv
  exact ⟨g,hi,hg,ho⟩


end FoldManifolds

