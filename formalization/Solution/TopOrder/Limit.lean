module
public import Solution.TopOrder.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The complete PDE chart stays a positive distance from the singular set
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

theorem Paired.to_singular (h : Paired p S) (hS : 0 < S.ε₀)
    (hh : 1/2 < p.h) (hc : 0 < c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ w ∈ singularSet p n (S.crit n),
      ∃ w' ∈ reached p n (S.m e n), ‖w'-w‖ ≤ c := by
  obtain ⟨C,_,hp⟩ := h
  filter_upwards [Ioc_mem_nhdsGT hS,((tendsto_delay hh).const_mul C).eventually
    (eventually_le_nhds (by simpa using hc))] with e he hi n w hw
  obtain ⟨v,hv,s,rfl⟩ := mem_iUnion₂.mp hw
  obtain ⟨π,_,hh⟩ := hp _ he _ _ hv
  refine ⟨_,unionArcs_mem hv (π.symm s),?_⟩
  have hs := hh (π.symm s)
  rw [π.apply_symm_apply] at hs
  exact hs.trans hi

theorem PairedPaths.top (h : PairedPaths j₀ B₀ R₀ S) :
    ∃ c > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), TopWitness (chosen p B₀ R₀) S c e := by
  have hc := half_pos (topGap_pos j₀.age h.radius.1)
  refine ⟨_,hc,?_⟩
  filter_upwards [Ioc_mem_nhdsGT h.small,h.pair.to_singular h.small q.domain.order hc] with e he hh
  obtain ⟨w,hw,h₀⟩ := h.top_separated he
  refine ⟨w,hw,fun w' hw' => ?_⟩
  obtain ⟨v,hv,hl⟩ := hh _ _ hw'
  rw [norm_sub_rev] at hl
  linarith only [hl,h₀ _ hv,norm_sub_le_norm_sub_add_norm_sub w w' v]

end FoldManifolds

