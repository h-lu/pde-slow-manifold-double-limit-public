module
public import Solution.Raw.Strip
public import Solution.Raw.Obstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of the two obstructions to arbitrarily small positive parameters
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

theorem RawSeries.conclusion (h : RawSeries j₀ R₀ δ M C S) (ha : q.branch.A ≤ q.block.Y)
    (hs : RawStrip {p with r := R₀} S) (hr : RawRates {p with r := R₀} S)
    (ho : ∀ e ∈ Ioc 0 S.ε₀, NoLocalTube {p with r := R₀} S e ∧
      RawNonuniform {p with r := R₀} S e) :
    Part83 {p with r := R₀} S := by
  have hc := h.core ha
  refine ⟨hc,hc.healthy q.domain.entry h.radius.1,hs,hr,C,h.positive,fun e he => ?_⟩
  obtain ⟨hx,hh⟩ := ho e he
  exact ⟨(h.times _ he).2.hom,h.passage he,
    hx.obstruction hc h.radius.1 (h.passage he pde) hh,hx,hh⟩

theorem raw_from_turn
    (ht : ∀ {p : Data} {q : PreparedModel p} {z : Corridor q} (j₀ : PathBounds z),
      ∀ᶠ R₀ in 𝓝[>] (0:ℝ), ∀ {δ M C : ℝ} {S : Family},
        RawSeries j₀ R₀ δ M C S → ∀ᶠ e in 𝓝[>] (0:ℝ),
        NoLocalTube {p with r := R₀} S e ∧ RawNonuniform {p with r := R₀} S e) :
    Theorem8_3 := by
  refine raw_result_of_models fun q hq => ?_
  obtain ⟨z⟩ := q.corridor
  obtain ⟨j₀,⟨j₁⟩⟩ := z.comparison_plan
  obtain ⟨δ,_,M,_,hr⟩ := j₀.raw_gate
  filter_upwards [hr,j₁.tubes,q.prescribed_witness,z.raw_strip,ht j₀] with R₀ hR hv hw hs ho
  obtain ⟨C,S,h⟩ := hR.series
  obtain ⟨E,hE,ha,hb,hc⟩ := ((show ∀ᶠ E in 𝓝[>] (0:ℝ), E ∈ Ioc 0 S.ε₀ from
    Ioc_mem_nhdsGT h.size.1).and ((h.rates hq hv (hw h)).and
      ((hs h).and (eventually_smaller (ho h))))).exists
  exact ⟨_,(h.narrow hE).conclusion hq hb ha hc⟩

end FoldManifolds
