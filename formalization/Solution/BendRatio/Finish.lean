module
public import Solution.BendRatio.Negative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative lower bound on the absolute terminal coefficient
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
variable {σ₀ ε δ γ κ α β θ η D' P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}
variable {P₁ P₂ : Col} {v₄ v₅ : D} {x₂ x₃ x₄ : E}


variable {W₃ W₄ W₅ W₆ : X} {χ Λ₀ : ℝ} {V₄ V₅ : Path}

namespace Accurate
variable (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
include g

variable (hy : Principal p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c)) y)
include hy

theorem drift_bound (hr : BendSpace p R D₀) :
    terminalRatio (bendFast p n e φ κ₀ c v₀ d v₀) y u ≤
      bendFast p n e φ κ₀ c v₀ d v₀ (past p e) 0 + grain p e := by
  refine (g.fast_law v₀).ratio_upper g.orbit.box hy (b := 1/5)
    ⟨by norm_num,by norm_num⟩ (grain_pos p e).le ?_
  intro t ht
  have hg := grain_pos p e
  have hi := (g.matched_size hy v₀ ht).trans
    (mul_le_of_le_one_right (mul_nonneg g.quad.response_pos.le hg.le) g.upper)
  have h₁ := mul_le_mul (g.orbit.vibration ht) hi (norm_nonneg _)
    (by linarith [g.orbit.step.posR])
  linarith only [h₁,mul_le_mul_of_nonneg_right hr.drift hg.le,g.diagonal_source hr.pulse ht,hg]

theorem ratio_negative (hr : BendSpace p R D₀) :
    terminalRatio (bendFast p n e φ κ₀ c v₀ d v₀) y u ≤ -grain p e := by
  apply le_of_mul_le_mul_left _ g.quad.pos
  have hi := mul_le_mul_of_nonneg_left (g.drift_bound hy hr) g.quad.pos.le
  linarith only [hi,g.initial_negative hr,
    mul_le_mul_of_nonneg_right g.quad.tiny.le (grain_pos p e).le,grain_pos p e]

end Accurate

end FoldManifolds

