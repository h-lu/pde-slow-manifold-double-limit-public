module
public import Solution.BendTransfer.Equations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform cost of changing the size or the sign of a difference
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

def changedError (p : Data) (d₀ : ℕ) (b C M N e a d d' : ℝ) :=
  bendError p d₀ b C M N e a d + bendError p d₀ b C M N e a d'


namespace Accurate
variable (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
  (g' : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d')
include g g'

theorem error_pair (hb : β ≤ 2/5) :
    Real.exp (β*(u-past p e))*changedError p d₀ b C M N e a d d' ≤ grain p e := by
  unfold changedError
  linarith only [g.budget hb,g'.budget hb,grain_pos p e]

theorem load_pair (v : W) (ht : t ∈ Icc (past p e) u) :
    ‖(bendForce p n e φ κ₀ c v₀ d v - bendForce p n e φ κ₀ c v₀ d' v) t‖ ≤
      changedError p d₀ b C M N e a d d' * ‖v‖ := by
  rw [Pi.sub_apply,changedError,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (bendIdeal p n e φ κ₀ c v₀ v t) _).trans
    (add_le_add (g.source_error v ht) ((norm_sub_rev _ _).le.trans (g'.source_error v ht)))

theorem start_pair (v : W) :
    ‖bendAt p n e φ κ₀ c v₀ d v (past p e) - bendAt p n e φ κ₀ c v₀ d' v (past p e)‖ ≤
      changedError p d₀ b C M N e a d d' * ‖v‖ := by
  rw [changedError,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (bendIdeal p n e φ κ₀ c v₀ v (past p e)) _).trans
    (add_le_add (g.entry_error v) ((norm_sub_rev _ _).le.trans (g'.entry_error v)))

end Accurate

end FoldManifolds

