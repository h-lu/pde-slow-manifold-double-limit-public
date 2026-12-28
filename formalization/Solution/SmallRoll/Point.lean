module
public import Solution.SmallRoll.Slow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Control at entry and transport to smaller exponential weights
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


theorem roll_mono (hi : i ≤ p.h) (hb : b ≤ B) (ht : l ≤ t) (x : ℝ → X) :
    ‖roll p i b l x t‖ ≤ ‖roll p i B l x t‖ := by
  rw [roll_norm hi,roll_norm hi]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht))) (norm_nonneg _)

namespace Falling
variable (g : Falling p d₀ n K b C M δ N e a u R A φ κ₀ c v₀)
include g

theorem weak_label : ‖lower p (-p.h) (ext v₀)‖ ≤ bulkSize p * grain p e := by
  have hi := g.weak_slow (left_mem_Icc.mpr g.stop.1)
  rwa [roll_start,g.slow_seed,g.kept_dir] at hi

theorem end_fast (hβ : β ≤ bulkRate p e) :
    Real.exp (β*(u-past p e))*|quadFast p n e φ κ₀ c v₀ u 0| ≤ grain p e := by
  refine le_trans ?_ g.endSize
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr g.stop.1)))
    ((coord_le _ _).trans (WithLp.norm_fst_le _ (rootCol p n e φ κ₀ u c v₀)))
    (abs_nonneg _) (Real.exp_pos _).le

theorem slow_late (hβ : β ≤ bulkRate p e/2)
    (hw : (grain p e)⁻¹ ≤ Real.exp (bulkRate p e/2)) (hb : 0 ≤ bulkRate p e)
    (ht : t ∈ Icc (past p e) u) (hs : past p e+1 ≤ t) :
    Real.exp (β*(t-past p e))*‖quadSlow p n e φ κ₀ c v₀ t‖ ≤ 4*grain p e := by
  rw [← div_inv_eq_mul 4 (grain p e),le_div_iff₀ (inv_pos.mpr (grain_pos p e)),mul_right_comm]
  refine le_trans ?_ (g.strong_slow ht)
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans ?_)
    (norm_nonneg _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr ht.1),
    mul_le_mul_of_nonneg_left hs hb]

end Falling

end FoldManifolds
