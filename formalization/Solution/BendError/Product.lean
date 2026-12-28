module
public import Solution.BendError.Slow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error of the mixed product at an arbitrary nonzero signed step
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

theorem product_error (v : W) (ht : t ∈ Icc (past p e) u) :
    ‖bendAt p n e φ κ₀ c v₀ d v t - bendIdeal p n e φ κ₀ c v₀ v t‖ ≤
      bendCharge p d₀ b C M N e*|d| *‖v‖ := by
  have hh := Icc_subset_Icc_right g.stop.2 ht
  have hp := productScale_nonneg p
  have hf := g.root.free_pos d₀ b C e
  have hb := g.root.bend_nn g.force g.launch
  have hs := (g.full_bound v₀ hh).trans (mul_le_of_le_one_right hf.le g.upper)
  rw [bendAt,bendIdeal,g.quad.bend_change]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (g.quad.bend_size n _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (g.path_error ht) (by positivity : 0 ≤ 6*productScale p))
    (g.shifted.full_bound v hh) (norm_nonneg _) (by positivity))
  have h₂ := (g.quad.bend_size n _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 6*productScale p))
    (g.column_error v ht) (norm_nonneg _) (by positivity))
  exact (add_le_add h₁ h₂).trans_eq (by unfold bendCharge; ring)

end Along

end FoldManifolds

