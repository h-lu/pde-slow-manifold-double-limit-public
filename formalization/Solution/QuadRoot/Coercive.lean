module
public import Solution.QuadRoot.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorption and the retained constant coordinate of the shifted problem
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}

theorem fastSlope_norm (x : X) : ‖fastSlope x‖ = 2*‖x‖ := by
  rw [fastSlope,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]

namespace EntryRow
variable (h : QuadCase p) (hw : EntryRow p n w v x₀)
include h hw

theorem coercive (hi : i ∈ Icc (-p.h) p.h)
    (hs : 4 * productScale p * ‖w‖ ≤ entryGap p) :
    entryGap p * ‖lower p i v‖ ≤ 2 * ‖lower p i x₀‖ := by
  have ha := shifted_coercive hi.2 h.sections.2.2.2.2.1 hw
  rw [rootGap,h.first,neg_neg,lower_add p hi.2] at ha
  have ht := ha.trans (norm_add_le _ _)
  have hb := fastProduct_lower (n := n) h.hh h.length hi (fastSlope w) v
  rw [fastSlope_norm] at hb
  linarith only [ht,hb,mul_le_mul_of_nonneg_right hs (norm_nonneg (lower p i v))]

theorem mean :
    |entryGap p * v 0 - x₀ 0| ≤ 2*‖w‖*‖lower p (-p.h) v‖ := by
  have ht := hw 0
  rw [μ_zero,zero_sub,h.first,neg_neg,lp.coeFn_add,Pi.add_apply,fastProduct_mean] at ht
  rw [ht,add_sub_cancel_right,← fastSlope_norm]
  exact mean_bound h.hh h.length _ _

theorem change (hx : EntryRow p n x₁ y₀ y₁) (b : ℝ) :
    EntryRow p n w (b • (y₀ - v))
      (fastProduct p n (fastSlope (b • (x₁ - w))) y₀ + b • (y₁ - x₀)) := by
  have hi : fastSlope (b • (x₁-w)) = b • (fastSlope x₁-fastSlope w) := by
    rw [fastSlope,fastSlope,fastSlope,smul_comm,smul_sub]
  intro j
  rw [hi,fastProduct_scale h.hh h.length,fastProduct_sub_right h.hh h.length,
    fastProduct_smul h.hh h.length,fastProduct_sub h.hh h.length]
  simp only [lp.coeFn_add,lp.coeFn_smul,lp.coeFn_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul]
  have h₁ := hw j
  have h₂ := hx j
  simp only [lp.coeFn_add,Pi.add_apply] at h₁ h₂
  linear_combination b*h₂ - b*h₁

end EntryRow

end FoldManifolds

