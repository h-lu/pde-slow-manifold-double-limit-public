module
public import Solution.BendSize.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative initial mean and a one-sided estimate during the flight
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

theorem diagonal_entry (hD : D₀*pulseSize p ≤ 1/1000) :
    bendAt p n e φ κ₀ c v₀ d v₀ (past p e) 0 ≤ -(9/10)*grain p e := by
  have h₁ := g.main_term (left_mem_Icc.mpr g.stop.1)
  rw [sub_self,mul_zero,Real.exp_zero,one_mul,g.slow_seed,g.kept_dir] at h₁
  have h₂ := (le_abs_self _).trans ((coord_le _ 0).trans (g.entry_error v₀))
  rw [lp.coeFn_sub,Pi.sub_apply] at h₂
  have hp := grain_pos p e
  linarith only [h₁,h₂,g.square,mul_le_mul_of_nonneg_right hD hp.le,hp,
    (mul_le_of_le_one_right (g.error_nn d) g.upper).trans g.unweighted]

theorem diagonal_source (hD : D₀*pulseSize p ≤ 1/1000) (ht : t ∈ Icc (past p e) u) :
    Real.exp (1/5*(t-past p e))*bendForce p n e φ κ₀ c v₀ d v₀ t 0 ≤ grain p e/100 := by
  have h₁ := g.main_term ht
  have h₂ := (le_abs_self _).trans (coord_le (bendForce p n e φ κ₀ c v₀ d v₀ t -
    bendIdeal p n e φ κ₀ c v₀ v₀ t) 0)
  rw [lp.coeFn_sub,Pi.sub_apply] at h₂
  have hp := grain_pos p e
  have he := (Real.exp_pos (1/5*(t-past p e))).le
  have h₃ := (mul_le_mul_of_nonneg_left h₂ he).trans ((g.err _ ht).trans
    (mul_le_of_le_one_right (by positivity) g.upper))
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hD hp.le,hp,
    mul_nonneg he (sq_nonneg ‖lower p 0 (quadSlow p n e φ κ₀ c v₀ t)‖)]

end Accurate

end FoldManifolds

