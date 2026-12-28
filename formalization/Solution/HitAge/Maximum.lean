module
public import Solution.HitAge.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The maximal reduced age controls every level of the PDE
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

variable {d₀ : ℕ} {V₁ : ℝ → ℝ} {i : Test} {E₁ E₂ : ℝ} {w₂ : W}

variable {D : Bounds}
namespace FixedPaired
variable (h : FixedPaired j₀ B₀ R₀ S)
include h

theorem top_age (hR : R ≤ R₀/4) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ w : W, ‖w‖ ≤ R → ∀ α ∈ Icc 0 p.ρ,
      e*hitMoment S e pde w α ≤ theta S R+η := by
  have hi := h.passage.selection.1.reduced_bdd h.radius.1 hR
  filter_upwards [h.exit_age hη,Ioc_mem_nhdsGT h.small] with e he h₁ w hw α hα
  have hx := ((h.physical h₁ pde).passage_time (hw.trans hR) hα).1.2
  have hy := (abs_le.mp (he w (hw.trans hR))).2
  have ht : (S.crit pde).T w ≤ theta S R := le_csSup hi
    (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hw))
  exact (mul_le_mul_of_nonneg_left hx h₁.1.le).trans (by linarith)

theorem final_age (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ w : W, ‖w‖ ≤ R₀/4 →
      |e*hitMoment S e pde w p.ρ - (S.crit pde).T w| ≤ η := by
  filter_upwards [h.exit_age hη,Ioc_mem_nhdsGT h.small] with e he h₁ w hw
  rw [h.hit_exit h₁ hw]
  exact he w hw

end FixedPaired

end FoldManifolds

