module
public import Solution.BendSize.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring the product estimate to the actual difference equation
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

theorem weighted_error (ht : t ∈ Icc (past p e) u) :
    Real.exp (1/5*(t-past p e))*bendError p d₀ b C M N e a d ≤ grain p e/1000 := by
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans ?_
    (bandFactor_bound (β := 2/5) (by norm_num) (ht.2.trans g.stop.2))) (g.error_nn _)) g.error
  exact Real.exp_le_exp.mpr (by linarith [ht.1])

theorem err (v : W) (ht : t ∈ Icc (past p e) u) :
    Real.exp (1/5*(t-past p e))*
      ‖bendForce p n e φ κ₀ c v₀ d v t-bendIdeal p n e φ κ₀ c v₀ v t‖ ≤
      grain p e/1000*‖v‖ := by
  refine (mul_le_mul_of_nonneg_left (g.source_error v ht) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (g.weighted_error ht) (norm_nonneg _)

theorem source (v : W) (hi : BendOrder p e i t) (ht : t ∈ Icc (past p e) u) :
    ‖roll p i (1/5) (past p e) (bendForce p n e φ κ₀ c v₀ d v) t‖ ≤
      (idealSize p+1)*grain p e*‖v‖ := by
  have hh := (hi.mem g.quad.hh).2
  have h₁ := g.ideal v hi ht
  have h₂ := g.err v ht
  rw [roll_norm hh] at h₁ ⊢
  have hx := norm_le_norm_sub_add (lower p i (bendForce p n e φ κ₀ c v₀ d v t))
    (lower p i (bendIdeal p n e φ κ₀ c v₀ v t))
  rw [← lower_sub p hh] at hx
  have he := hx.trans (add_le_add_left (norm_lower_le _ hh _) _)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he (Real.exp_pos (1/5*(t-past p e))).le,
    mul_nonneg (grain_pos p e).le (norm_nonneg v)]

theorem unweighted : bendError p d₀ b C M N e a d ≤ grain p e/1000 := by
  simpa using g.weighted_error (left_mem_Icc.mpr g.stop.1)

end Accurate

end FoldManifolds

