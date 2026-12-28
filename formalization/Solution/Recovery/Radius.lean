module
public import Solution.Recovery.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common extension past the open label ball
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H N R c C₀ : ℝ} {S : Family}
variable {a T δ : ℝ} {κ : ℕ → Critical}

theorem buildPath_resize (p : Data) (n : ℕ) (e τ r : ℝ) (v : X) (Z : Path) (j : ℕ) :
    buildPath {p with r := r} n e τ v Z j = buildPath p n e τ v Z j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [buildPath, buildPath, ih]
    rfl

theorem increments_resize (p : Data) (n : ℕ) (e τ r : ℝ) (v : X) (Z : Path) :
    increments {p with r := r} n e τ v Z = increments p n e τ v Z := by
  ext1 j
  rw [increments, increments, buildPath_resize]
  rfl

theorem assemble_resize (p : Data) (n : ℕ) (e r : ℝ) (f : Frame) :
    assemble {p with r := r} n e f = assemble p n e f := by
  simp only [assemble, increments_resize]
  rfl

theorem initialCharts_resize (p : Data) (r : ℝ) (κ : ℕ → Critical) (A : ℝ → ℝ → ℝ) :
    initialCharts {p with r := r} κ A = initialCharts p κ A := by
  funext e n
  rw [initialCharts, initialCharts, chartFrame, chartFrame, assemble_resize]
  rfl

theorem ChartPlan.family_resize (q : ChartPlan p C₀) (r r' E : ℝ) (κ : ℕ → Critical)
    (raw : ℝ → ℕ → Raw) : q.family r E κ raw = q.family r' E κ raw := by
  simp only [ChartPlan.family,initialCharts_resize]

theorem radius_double :
    Tendsto (fun x : ℝ => 2*x) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.mono self_mem_nhdsWithin fun r hr => show 0 < 2*r from mul_pos (by norm_num) hr)
  simpa using! (continuous_const.mul continuous_id' : Continuous (fun x : ℝ => 2*x)).continuousAt
    (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

def enlarged (p : Data) := {p with r := 2*p.r}

/-- All section and chart estimates hold with the identical family at both radii. -/
structure ChartNeighborhood (p : Data) (l : ℕ) (K b C M a T c δ : ℝ) (S : Family) : Prop extends
    EmbeddedCharts p l K b C M a T c δ S where
  large : EmbeddedCharts (enlarged p) l K b C M a T c δ S
  core : SectionCore p K S
  larger_core : SectionCore (enlarged p) K S

theorem SectionCore.entrances (hk : SectionCore p K S) (n : ℕ) : EntranceData p n (S.crit n) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hg⟩ := hk
  exact (hg n).1.data

theorem ChartPlan.neighborhood (q : ChartPlan p C₀)
    (h : ForceJets p l K b C M) (hs : Sections p) (ha : Admissible p.R)
    (hc : mixedExponent p l b C ≤ c)
    (hC : 400*c ≤ C₀) (hb : 1 ≤ p.B) (hB : (10*C₀+1)/deltaH p ≤ p.B) :
    ∃ δ > 0, ∃ κ : ℕ → Critical, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E,
      ∀ raw E', E' ∈ Ioc 0 E →
      ChartNeighborhood {p with r := r} l K b C M q.c q.M c δ (q.family r E' κ raw) := by
  obtain ⟨δ,hδ,hd⟩ := q.embeddings h hs hc hC hb hB
  obtain ⟨κ,hκ⟩ := hs.section_core h.order h.length h.alg ha
  refine ⟨δ,hδ,κ,?_⟩
  filter_upwards [hd,radius_double.eventually hd,hκ,radius_double.eventually hκ]
    with r hr hr' hk hk'
  obtain ⟨E₁,h₁,u⟩ := hr
  obtain ⟨E₂,h₂,v⟩ := hr'
  refine ⟨min E₁ E₂,⟨lt_min h₁.1 h₂.1,(min_le_left _ _).trans h₁.2⟩,fun raw E hE => ?_⟩
  let S := q.family r E κ raw
  have hu := hE.2.trans (min_le_left _ _)
  have hv := hE.2.trans (min_le_right _ _)
  have h₀ : E ∈ Ioo 0 (1/16) := ⟨hE.1,(hu.trans h₁.2).trans_lt q.small.2⟩
  have hu' := hk S rfl h₀
  have hv' := hk' S rfl h₀
  refine ⟨u κ hu'.entrances raw E ⟨hE.1,hu⟩,?_,hu',hv'⟩
  rw [q.family_resize r (2*r)]
  exact v κ hv'.entrances raw E ⟨hE.1,hv⟩

end FoldManifolds
