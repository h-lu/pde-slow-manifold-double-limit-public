module
public import Solution.Recovery.Radius
public import Solution.Selection.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local charts in the quantifier order of the three limit theorems
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H N R c C₀ : ℝ} {S : Family}
variable {a T δ : ℝ} {κ : ℕ → Critical}

variable {h L : ℝ} {R : Reaction} {χ : ℝ → ℝ}

theorem ForceJets.exponent (hf : ForceJets p l K b C M) (B : ℝ) :
    ForceJets {p with B := B} l K b C M :=
  ⟨⟨hf.order,hf.length,hf.alg,hf.jets,hf.budget,hf.cutoff,hf.scale,hf.entry,hf.margin⟩,
    hf.extra,hf.radial⟩

theorem local_neighborhood (hh : 1/2 < h) (hL : 0 < L) (hR : Admissible R) (hχ : Cutoff χ) :
    ∀ᶠ D in 𝓝[>] (0:ℝ), ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      let p : Data := ⟨h,L,R,χ,D,s.1,s.2,0,0⟩
      ∃ l K b C M c, 0 < c ∧ ForceJets p l K b C M ∧ Sections p ∧
        ∀ C₀ ≥ 400*c, ∀ᶠ B in atTop, 1 ≤ B ∧ (10*C₀+1)/deltaH p ≤ B ∧
          ∃ q : ChartPlan {p with B := B} C₀, ∃ δ > 0, ∃ κ : ℕ → Critical,
          ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E, ∀ raw E', E' ∈ Ioc 0 E →
            ChartNeighborhood {p with B := B, r := r} l K b C M q.c q.M c δ
              (q.family r E' κ raw) := by
  obtain ⟨l,K,b,C,hn⟩ := local_domains hh hL hR hχ
  filter_upwards [hn] with D hD
  filter_upwards [local_core hh hL hR χ hD.1,hD.2] with s hs h₁
  let p : Data := ⟨h,L,R,χ,D,s.1,s.2,0,0⟩
  obtain ⟨C',M,hf⟩ := h₁.more_jets
  let c := mixedExponent p l b C'
  have hc : 0 < c := hf.exponent_pos
  refine ⟨l,K,b,C',M,c,hc,hf,hs.1 0 0,fun C₀ hC => ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((10*C₀+1)/deltaH p)]
    with B hB hb
  have he := hf.exponent B
  have ht : mixedExponent {p with B := B} l b C' ≤ c := (mixedExponent_rank p B l b C').le
  have hU := he.uniform_steps hB (ht.trans (by linarith)) hb
  obtain ⟨q⟩ := hU.local_plan he.toCutDomain hB (mul_pos (by norm_num) (Real.exp_pos _))
    (hs.1 B 0) hR
  exact ⟨hB,hb,q,q.neighborhood he (hs.1 B 0) hR ht hC hB hb⟩

end FoldManifolds
