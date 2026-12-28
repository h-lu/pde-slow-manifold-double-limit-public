module
public import Solution.Entry.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The same entrance constants at all ranks of a constructed family
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e K b C M R L t r δ d : ℝ} {k : Critical} {f : Frame}
  {S : Family} {g : W → W} {y z v w : W} {x : D} {a T c C₀ : ℝ}

variable {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw} {E : ℝ}

structure EntranceCharts (p : Data) (l : ℕ) (K b C M a T c δ : ℝ) (S : Family) : Prop extends
    StableCharts p l K b C M a T c δ S where
  graphs : ∃ L > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ n, EntranceReady p n e L (S.crit n) (S.m e n).ψ

namespace ChartPlan
variable (q : ChartPlan p C₀)
  (hq : StableCharts {p with r := r} l K b C M q.c q.M c δ (q.family r E κ raw))
include hq

theorem axis_chart (hE : E ≤ q.E) (he : e ∈ Ioc 0 E) (n : ℕ) (ht : t ∈ Icc 0 (q.endL e)) :
    ((q.family r E κ raw).m e n).ψ (par t 0) =
      pt (flat (q.A e t)) (flat (clock p e t)) :=
  q.through e ⟨he.1,he.2.trans hE⟩ r hq.root.radius n _ (hq.entrances n) _
    ((hq.start e he).2.2 n).1.construction t ht

theorem origin (hE : E ≤ q.E) (e : ℝ) (he : e ∈ Ioc 0 E) (n : ℕ) :
    ((q.family r E κ raw).m e n).ψ (par 0 0) =
      pt (flat (ai p e)) (flat p.b) := by
  have hh := q.anchor e ⟨he.1,he.2.trans hE⟩
  have ht : 0 < q.endL e := hh.prepared.2.2.2.2.1.trans hh.larger.1
  rw [q.axis_chart hq hE he n (left_mem_Icc.mpr ht.le),hh.prepared.2.2.1,
    clock,mul_zero,sub_zero]

omit hq in
theorem entrances (h : ForceJets p l K b C M)
    (hs : Sections p) (ha : Admissible p.R) (hc : mixedExponent p l b C ≤ c)
    (hC : 400*c ≤ C₀) (hb : 1 ≤ p.B) (hB : (10*C₀+1)/deltaH p ≤ p.B) :
    ∃ δ > 0, ∃ κ : ℕ → Critical, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E,
      ∀ raw E', E' ∈ Ioc 0 E →
      EntranceCharts {p with r := r} l K b C M q.c q.M c δ (q.family r E' κ raw) := by
  obtain ⟨δ,hδ,κ,hk⟩ := q.stable h hs ha hc hC hb hB
  refine ⟨δ,hδ,κ,?_⟩
  filter_upwards [hk] with r h₀
  obtain ⟨E,hE,hh⟩ := h₀
  have hv := hh (fun _ _ => ⟨0,0,0⟩) E ⟨hE.1,le_rfl⟩
  obtain ⟨L,hL,hg⟩ := hv.entry hb (q.origin hv hE.2)
  obtain ⟨d,hd,h₁⟩ := short_parameter (hg.and
    (Ioc_mem_nhdsGT hE.1 : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 E))
  have hd' := (h₁ d ⟨hd.1,le_rfl⟩).2.2
  exact ⟨d,⟨hd.1,hd'.trans hE.2⟩,fun raw E' he =>
    ⟨hh raw _ ⟨he.1,he.2.trans hd'⟩,L,hL,fun _ hu => (h₁ _ ⟨hu.1,hu.2.trans he.2⟩).1⟩⟩

end ChartPlan


end FoldManifolds

