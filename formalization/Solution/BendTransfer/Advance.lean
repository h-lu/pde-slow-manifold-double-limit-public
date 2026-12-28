module
public import Solution.BendTransfer.Start
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strong difference of two quotient responses remains exponentially small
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

def diffFactor (p : Data) := 2*(2/entryGap p+100)

theorem QuadCase.diff_pos (h : QuadCase p) : 0 < diffFactor p := by
  have := h.pos
  unfold diffFactor
  positivity


namespace Accurate
variable (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
  (g' : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d')
include g g'

theorem forward_pair (v : W) :
    Real.exp (-1/100*(u-past p e))*
      ‖bendFast p n e φ κ₀ c v₀ d v u - bendFast p n e φ κ₀ c v₀ d' v u‖ ≤
      diffFactor p * (changedError p d₀ b C M N e a d d' * ‖v‖) := by
  have h₁ := ((g.fast_law v).sub (g'.fast_law v) g.quad).forward g.orbit.box
    (i := p.h) ⟨by linarith [g.quad.hh],le_rfl⟩
    (mul_nonneg (add_nonneg (g.error_nn d) (g'.error_nn d')) (norm_nonneg v))
    (fun _ ht => by rw [lower_self]; exact g.load_pair g' v ht) (right_mem_Icc.mpr g.stop.1)
  rw [roll_norm le_rfl,lower_self,lower_self] at h₁
  refine h₁.trans ?_
  unfold diffFactor changedError
  have h₂ := g.initial_pair g' v
  unfold changedError at h₂
  linarith only [h₂]

theorem terminal_pair (v : W) :
    Real.exp (1/5*(u-past p e))*
      ‖bendFast p n e φ κ₀ c v₀ d v u - bendFast p n e φ κ₀ c v₀ d' v u‖ ≤
      diffFactor p * (grain p e * ‖v‖) := by
  have hf := mul_le_mul_of_nonneg_left (g.forward_pair g' v)
    (Real.exp_pos (21/100*(u-past p e))).le
  rw [← mul_assoc,← Real.exp_add,show 21/100*(u-past p e)+ -1/100*(u-past p e) =
    1/5*(u-past p e) by ring] at hf
  refine hf.trans ?_
  rw [mul_left_comm,← mul_assoc (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (g.error_pair g' (by norm_num)) (norm_nonneg _)) g.quad.diff_pos.le

end Accurate

end FoldManifolds
