module
public import Solution.BendError.Feedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feedback absorption for the slow derivative difference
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

theorem slow_bound_diff (v : W) (ht : t ∈ Icc (past p e) u) :
    ‖bendSlow p n e φ κ₀ c v₀ d v t‖ ≤ slowBendCharge p d₀ b C e*a*‖v‖ := by
  have ha := g.slow.ha
  have hp := productScale_nonneg p
  have hf := g.root.free_pos d₀ b C e
  have hn : 0 ≤ 4*a*productScale p*freeCost p d₀ b C e*‖v‖ := by positivity
  have h := (g.slow_law v).absorb_rows (S := fun _ => False)
    ⟨fun _ hj => hj.elim,fun k _ => slowRate_nonneg p g.slow.he.1.le k⟩
    g.slow.lip (g.slow.absorb le_rfl g.stop.2) (Area.constant hn _ _)
    (fun s hs => (norm_add_le _ _).trans (add_le_add (g.linear_bound s hs _)
      (g.feedback_bound v hs))) _ ht
  rw [edgeNorm_forward,g.slow_start,norm_zero,mul_zero,zero_add] at h
  refine h.trans ?_
  unfold slowBendCharge
  linarith only [mul_le_mul_of_nonneg_right (SlowBox.interval le_rfl g.stop.2) hn]

end Along

end FoldManifolds
