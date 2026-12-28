module
public import Solution.BendDetector.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normalized functional follows the actual inverse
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
variable {L₁ : E →L[ℝ] ℝ} {P₃ P₄ : Col} {v₆ v₇ : D}

namespace Accurate
variable (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
include g

variable (hy : Principal p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c)) y)
include hy

theorem read_bound (v : W) :
    ‖readBend p n e φ κ₀ c v₀ d u y v‖ ≤ bendRatioBound p*‖v‖ := by
  rw [readBend_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (grain_pos p e)),
    inv_mul_le_iff₀ (grain_pos _ _)]
  exact (g.ratio_bound hy v).trans_eq (by ring)

theorem read_lower (hr : BendSpace p R D₀) :
    1 ≤ ‖readBend p n e φ κ₀ c v₀ d u y v₀‖ := by
  rw [readBend_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (grain_pos p e)),
    le_inv_mul_iff₀ (grain_pos _ _),mul_one]
  exact le_trans (le_neg.mpr (g.ratio_negative hy hr)) (neg_le_abs _)

theorem probe_follows (h : Split P₁) (x : E) :
    ‖bendProbe p n e φ κ₀ c v₀ d u y P₁ x‖ * ‖dagger P₁‖ ≤
      bendRatioBound p*‖dagger P₁ x‖ := by
  change ‖leastSize P₁ • readBend p n e φ κ₀ c v₀ d u y (labelPart p e (dagger P₁ x))‖ * _ ≤ _
  rw [norm_smul,Real.norm_of_nonneg h.least_pos.le,leastSize,mul_right_comm,
    inv_mul_cancel₀ h.inverse_pos.ne',one_mul]
  exact (g.read_bound hy _).trans (mul_le_mul_of_nonneg_left (labelPart_norm _ _ _)
    (zero_le_one.trans g.quad.ratio_large))

end Accurate

end FoldManifolds

