module
public import Solution.FixedPath.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp lower rates on the same charts for every admissible scale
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

theorem PreparedModel.fixed_fold_witness (q : PreparedModel p) (hβ : exponent p = 2/3) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {B : ℝ} {S : Family} {z : Corridor q} {j₀ : PathBounds z},
      FixedPaired j₀ B r S → ∃ c > 0, ∀ᶠ e in 𝓝[>] (0:ℝ),
        IntrinsicWitness (chosen p B r) S c e := by
  obtain ⟨L,hL,hi⟩ := q.separate_flat
  obtain ⟨d,hd,hh⟩ := q.homogeneous_delay
  filter_upwards [hi] with r hr B S z j₀ h
  obtain ⟨C,hC,hc⟩ := h.passage.selection.2.2
  refine ⟨_,mul_pos hL hd,?_⟩
  filter_upwards [hh,Ioc_mem_nhdsGT h.small] with e he he'
  obtain ⟨h₀,h₁⟩ := hc e he'
  have ht := he _ hC _ (past_bounds (chosen p B r) q.domain.order e).2.le _ _ h₀
  refine ⟨_,(h₁ pde).1.endpoint h.radius.1 h₀.2.2.2.1.1 pde,fun w hw => ?_⟩
  rw [h.series] at hw
  change L*d*delay p e ≤ ‖obs p (-p.h) (flatPair _ _ - w)‖
  rw [delay,hβ,mul_assoc]
  exact (mul_le_mul_of_nonneg_left ht hL.le).trans (hr _ _ hw _ _)

theorem FixedPaired.close_rates (h : FixedPaired j₀ B₀ R₀ S) (hB : 0 < B₀)
    (hi : ∃ c > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), IntrinsicWitness (chosen p B₀ R₀) S c e) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), PartB (chosen p B₀ R₀) (S.narrow E) := by
  obtain ⟨c,hc,h₁⟩ := hi
  obtain ⟨d,hd,h₂⟩ := h.top
  filter_upwards [Ioc_mem_nhdsGT h.small,eventually_smaller h₁,eventually_smaller h₂]
    with E hE ha hb using (h.narrow hE).partB hB hc hd ha hb


end FoldManifolds

