module
public import Solution.SmallVector.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost of removing the clock and the omitted axes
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


def unitPrice (e E₀ : ℝ) := 12*(E₀+2)*e⁻¹

namespace HeatBasis
variable (h : HeatBasis p n e E₀ φ κ₀ t c P₁)
include h

theorem price_pos : 0 < unitPrice e E₀ := by
  have he := h.ep.1
  have hE := zero_lt_one.trans_le h.price
  unfold unitPrice
  positivity

theorem unit_width (hv : ‖P₁ v₄‖ ≤ 2*leastSize P₁) :
    |v₄.fst| + widthSum p n e φ κ₀ t c v₄.snd ≤ unitPrice e E₀ * leastSize P₁ := by
  have he := h.ep.1
  have ht := h.mean v₄
  have h₁ : ‖P₁ (par 0 v₄.snd)‖ ≤ ‖P₁ v₄‖ + |v₄.fst| *(E₀+1) := by
    have hd : P₁ (par 0 v₄.snd) = P₁ v₄ - v₄.fst • P₁ (par 1 0) := by
      conv_rhs => lhs; rw [par_split v₄,map_add,map_smul]
      rw [add_sub_cancel_left]
    rw [hd]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.speed (abs_nonneg _)
  apply le_of_mul_le_mul_left _ he
  have hi : e*(unitPrice e E₀ * leastSize P₁) = 12*(E₀+2)*leastSize P₁ := by
    unfold unitPrice
    rw [← mul_assoc,← mul_assoc e,mul_assoc e _ e⁻¹,mul_left_comm e,mul_inv_cancel₀ he.ne',mul_one]
  rw [hi]
  have hE := h.price
  have h₂ := mul_le_mul_of_nonneg_left ((h.angle v₄.snd).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num))) he.le
  have h₃ := mul_le_mul_of_nonneg_right (ht.trans hv) (show 0 ≤ E₀+1 by linarith)
  have h₄ := (mul_le_of_le_one_left (norm_nonneg (P₁ v₄)) h.ep.2).trans hv
  have h₅ := (norm_nonneg (P₁ v₄)).trans hv
  linarith only [h₂,h₃,h₄,h₅,ht,hv,mul_le_mul_of_nonneg_right hE h₅]

end HeatBasis

end FoldManifolds

