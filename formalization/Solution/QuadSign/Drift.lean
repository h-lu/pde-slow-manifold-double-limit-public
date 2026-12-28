module
public import Solution.QuadSign.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlling drift of the principal coefficient with the signed mean estimate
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

theorem drift (hy : Principal p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c)) y) :
    terminalRatio (quadFast p n e φ κ₀ c v₀) y u ≤
      quadFast p n e φ κ₀ c v₀ (past p e) 0 + 2000000*R^2 := by
  refine (g.fast_eq v₀).ratio_upper g.orbit.box hy (b := 1/100)
    ⟨le_rfl,by norm_num⟩ (by positivity) ?_
  intro t ht
  have hh := mul_le_mul (g.orbit.vibration ht) (g.principal_norm hy ht)
    (norm_nonneg _) (by linarith [g.orbit.step.posR])
  exact (add_le_add hh (g.mean_force ht)).trans (by nlinarith only [sq_nonneg R])

theorem negative_ratio (hy : Principal p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c)) y) :
    terminalRatio (quadFast p n e φ κ₀ c v₀) y u ≤ -(R^2) := by
  apply le_of_mul_le_mul_left _ g.quad.pos
  have hv := mul_le_mul_of_nonneg_left (g.drift hy) g.quad.pos.le
  linarith only [hv,g.initial_mean,mul_le_mul_of_nonneg_right g.quad.tiny.le (sq_nonneg R),
    sq_nonneg R]

end SurfaceTest

end FoldManifolds

