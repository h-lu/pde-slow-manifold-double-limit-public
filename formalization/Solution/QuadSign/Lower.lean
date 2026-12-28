module
public import Solution.QuadSign.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict end-time sign on the boundary of the finite label ball
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}

namespace SurfaceTest
variable (g : SurfaceTest p d₀ n m K b C M δ N e a u R A φ κ₀ c v₀)
include g

theorem negative :
    2*Real.exp ((u-past p e)/100)*quadFast p n e φ κ₀ c v₀ u 0 ≤ -(R^2) := by
  obtain ⟨y,hy⟩ := g.orbit.box.homogeneous n
  have hn := g.negative_ratio hy
  rw [terminalRatio,div_le_iff₀ hy.positive] at hn
  have he := hy.lower
  rw [abs_of_pos hy.positive] at he
  have hp := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ 2*Real.exp ((u-past p e)/100) by positivity)
  linarith only [hp,mul_le_mul_of_nonneg_left he (sq_nonneg R)]

end SurfaceTest

end FoldManifolds

