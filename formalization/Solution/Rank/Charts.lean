module
public import Solution.Rank.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of the lifted charts, inverses and tangent projections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H N R c C₀ : ℝ} {S : Family}
variable {a T δ : ℝ} {κ : ℕ → Critical}
variable {R d : ℝ}

theorem EmbeddedCharts.rank_jets (q : EmbeddedCharts p l K b C M a T c δ S)
    (hs : RootStability p d R) (he : e ∈ Ioc 0 S.ε₀) :
    ∃ F, RankJets p l K b C M e (strongStep p l b C) (Real.exp (c/e)) d R S F := by
  choose F hF using fun n => (q.plan he n).wide.jets (q.plan he n).base.smooth q.force
    (q.plan he n).chain
  exact ⟨F,q.force,hs,(q.plan he 0).chain,q.entrances,fun n => (q.recovery he n).seed,hF⟩

structure StableCharts (p : Data) (l : ℕ) (K b C M a T c δ : ℝ) (S : Family) : Prop extends
    ChartNeighborhood p l K b C M a T c δ S where
  stability : ∃ d R, RootStability (enlarged p) d R

namespace StableCharts
variable (q : StableCharts p l K b C M a T c δ S)
include q

theorem uniform (he : e ∈ Ioc 0 S.ε₀) :
    ∃ D > 0, UniformCharts (lifted S e) D (strip (horizon p e) (2*p.r)) ∧
      ∀ n, Embedded n (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) ∧
        BiLip D (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) := by
  obtain ⟨D,hD,hv⟩ := q.simultaneous he
  obtain ⟨d,R,hs⟩ := q.stability
  obtain ⟨F,hF⟩ := q.large.rank_jets hs he
  have ha : 2*p.r < 2*(enlarged p).r := by change _ < 2*(2*p.r); linarith [q.root.radius]
  exact ⟨D,hD,uniformCharts_of_deriv hD (fun n => (hv n).1)
    (hF.full_value (q.large.plan he) ha) (hF.full_derivative (q.large.plan he) ha),
    fun n => (hv n).2⟩

theorem derivative_uniform_continuous (he : e ∈ Ioc 0 S.ε₀) :
    UniformContinuousOn (fderiv ℝ (lifted S e pde)) (strip (horizon p e) p.r) := by
  obtain ⟨_,_,hh,_⟩ := q.uniform he
  exact hh.uniform_deriv (by linarith [q.root.radius])

end StableCharts

theorem ChartPlan.stable (q : ChartPlan p C₀) (h : ForceJets p l K b C M)
    (hs : Sections p) (ha : Admissible p.R) (hc : mixedExponent p l b C ≤ c)
    (hC : 400*c ≤ C₀) (hb : 1 ≤ p.B) (hB : (10*C₀+1)/deltaH p ≤ p.B) :
    ∃ δ > 0, ∃ κ : ℕ → Critical, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E,
      ∀ raw E', E' ∈ Ioc 0 E →
      StableCharts {p with r := r} l K b C M q.c q.M c δ (q.family r E' κ raw) := by
  obtain ⟨δ,hδ,κ,hk⟩ := q.neighborhood h hs ha hc hC hb hB
  obtain ⟨d,_,R,_,hr⟩ := hs.root_stability h.order h.length h.alg
  refine ⟨δ,hδ,κ,?_⟩
  filter_upwards [hk,radius_double.eventually hr] with r h₁ h₂
  obtain ⟨E,hE,hh⟩ := h₁
  exact ⟨E,hE,fun raw d₀ hd => ⟨hh raw d₀ hd,d,R,h₂⟩⟩

theorem stable_charts_local {h L : ℝ} {R : Reaction} {χ : ℝ → ℝ}
    (hh : 1/2 < h) (hL : 0 < L) (hR : Admissible R) (hχ : Cutoff χ) :
    ∀ᶠ D in 𝓝[>] (0:ℝ), ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      let p : Data := ⟨h,L,R,χ,D,s.1,s.2,0,0⟩
      ∃ l K b C M c, 0 < c ∧ ForceJets p l K b C M ∧ Sections p ∧
        ∀ C₀ ≥ 400*c, ∀ᶠ B in atTop, 1 ≤ B ∧ (10*C₀+1)/deltaH p ≤ B ∧
          ∃ q : ChartPlan {p with B := B} C₀, ∃ δ > 0, ∃ κ : ℕ → Critical,
          ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E, ∀ raw E', E' ∈ Ioc 0 E →
            StableCharts {p with B := B, r := r} l K b C M q.c q.M c δ
              (q.family r E' κ raw) := by
  filter_upwards [local_neighborhood hh hL hR hχ] with D hD
  filter_upwards [hD] with s hs
  obtain ⟨l,K,b,C,M,c,hc,hf,h₀,hh'⟩ := hs
  refine ⟨l,K,b,C,M,c,hc,hf,h₀,fun C₀ hC => ?_⟩
  filter_upwards [hh' _ hC] with B hB
  obtain ⟨h₁,h₂,q,δ,hδ,κ,hk⟩ := hB
  have hB₀ : Sections ⟨h,L,R,χ,D,s.1,s.2,B,0⟩ := h₀
  obtain ⟨d,_,R',_,hr⟩ := hB₀.root_stability hf.order hf.length hf.alg
  refine ⟨h₁,h₂,q,δ,hδ,κ,?_⟩
  filter_upwards [hk,radius_double.eventually hr] with r hr' h₂'
  obtain ⟨E,hE,ht⟩ := hr'
  exact ⟨E,hE,fun raw E' hE' => ⟨ht raw E' hE',d,R',h₂'⟩⟩

end FoldManifolds
