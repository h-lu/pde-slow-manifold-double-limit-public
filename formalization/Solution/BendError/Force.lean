module
public import Solution.BendError.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One bound on both errors, including the entry row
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

namespace Along
variable (g : Along p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
include g

theorem entry_error (v : W) :
    ‖bendAt p n e φ κ₀ c v₀ d v (past p e) - bendIdeal p n e φ κ₀ c v₀ v (past p e)‖ ≤
      bendError p d₀ b C M N e a d*‖v‖ := by
  refine (g.product_error v (left_mem_Icc.mpr g.stop.1)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) (norm_nonneg _))
  exact mul_nonneg (mul_nonneg zero_le_two g.slow_charge_nn) g.slow.ha

theorem source_error (v : W) (ht : t ∈ Icc (past p e) u) :
    ‖bendForce p n e φ κ₀ c v₀ d v t - bendIdeal p n e φ κ₀ c v₀ v t‖ ≤
      bendError p d₀ b C M N e a d*‖v‖ := by
  have hc := g.cross_bound (i := p.h) ⟨by linarith [g.quad.hh],le_rfl⟩
    (bendSlow p n e φ κ₀ c v₀ d v) ht
  rw [lower_self,lower_self] at hc
  rw [bendForce,add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  unfold bendError
  linarith only [hc,g.slow_bound_diff v ht,g.product_error v ht,
    norm_nonneg (bendSlow p n e φ κ₀ c v₀ d v t)]

end Along

end FoldManifolds

