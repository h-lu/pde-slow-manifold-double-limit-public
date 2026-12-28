module
public import Solution.BendTransfer.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of the elliptic data without a third derivative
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
variable {d' : ℝ}

namespace Accurate
variable (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
  (g' : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d')
include g g'

theorem initial_pair (v : W) :
    ‖(bendFast p n e φ κ₀ c v₀ d v - bendFast p n e φ κ₀ c v₀ d' v) (past p e)‖ ≤
      (2/entryGap p)*(changedError p d₀ b C M N e a d d' * ‖v‖) := by
  have h := EntryRow.coercive g.quad ((g.start_law v).sub (g'.start_law v) g.quad)
    (i := p.h) ⟨by linarith [g.quad.hh],le_rfl⟩ g.dev_absorb
  rw [lower_self,lower_self] at h
  rw [Pi.sub_apply]
  apply le_of_mul_le_mul_left _ g.quad.pos
  rw [← mul_assoc,mul_div_cancel₀ _ g.quad.pos.ne']
  exact h.trans (mul_le_mul_of_nonneg_left (g.start_pair g' v) zero_le_two)

end Accurate

end FoldManifolds

