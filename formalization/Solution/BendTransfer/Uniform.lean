module
public import Solution.BendTransfer.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong rank-one approximation with a single reference coefficient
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

def bendRemainder (p : Data) := diffFactor p + riseCost p*bendResponse p + 1

theorem QuadCase.remainder_pos (h : QuadCase p) : 0 < bendRemainder p := by
  have := h.diff_pos
  have := h.response_pos
  have := zero_lt_one.trans_le (riseCost_one p)
  unfold bendRemainder
  positivity


namespace Accurate
variable (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
  (g' : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d')
include g g'

theorem fast_transfer (hy : Principal p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c)) y)
    (hu : past p e + bendWait p ≤ u) (v : W) :
    let x := bendFast p n e φ κ₀ c v₀ d' v
    Real.exp (1/5*(u-past p e))*
      ‖bendFast p n e φ κ₀ c v₀ d v u - terminalRatio x y u • y u‖ ≤
      (diffFactor p + riseCost p*bendResponse p)*grain p e*‖v‖ := by
  intro x
  have h := norm_sub_le_norm_sub_add_norm_sub (bendFast p n e φ κ₀ c v₀ d v u)
    (x u) (terminalRatio x y u • y u)
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [mul_add]
  exact (add_le_add (g.terminal_pair g' v) (g'.complement hy hu v)).trans_eq (by ring)

end Accurate

theorem Accurate.slow_terminal (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
    (v : W) : Real.exp (1/5*(u-past p e))*‖bendSlow p n e φ κ₀ c v₀ d v u‖ ≤
      grain p e*‖v‖ := by
  refine (mul_le_mul_of_nonneg_left ((g.slow_bound_diff v (right_mem_Icc.mpr g.stop.1)).trans
    (mul_le_mul_of_nonneg_right (g.slow_charge_le d) (norm_nonneg _))) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((g.budget (by norm_num)).trans
    (by linarith [grain_pos p e])) (norm_nonneg _)

end FoldManifolds

