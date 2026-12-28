module
public import Solution.Reentry.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing the small chart displacement on the initial block
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}

theorem SlowBox.loss_nn (h : SlowBox p e a) : 0 ≤ fluxLoss p e a :=
  mul_nonneg (weakBlockGain_pos _ _).le (mul_nonneg h.lip h.length.le)

namespace Echo
variable (h : Echo p e a d x y z L w)
include h

theorem recovery (hv : Encodes p e a w v)
    (hp : P (J p e) ((z-y) (past p e)-v) = (z-y) (past p e)-v) :
    ‖(z-y) (past p e)-v‖ ≤ fluxLoss p e a *
      (14*‖(z-y) (past p e)‖ + 28*packetCost p a d w) := by
  rw [fluxLoss,mul_assoc]
  apply weakBlockGain_bound h.box h.width hp
  intro j hj
  have he : shortHeat p e ((z-y) (past p e)-v) j =
      shortHeat p e ((z-y) (past p e)) j - shortHeat p e v j := by
    rw [shortHeat_coord h.box,shortHeat_coord h.box,shortHeat_coord h.box,lp.coeFn_sub,
      Pi.sub_apply,mul_sub]
  have hm := h.mode hv hj
  have hi := h.early j
  rw [he,abs_le]
  constructor <;> linarith only [(abs_le.mp hm).1,(abs_le.mp hm).2,
    (abs_le.mp hi).1,(abs_le.mp hi).2]

theorem displacement (hv : Encodes p e a w v)
    (hp : P (J p e) ((z-y) (past p e)-v) = (z-y) (past p e)-v)
    (hs : fluxLoss p e a ≤ 1/28) :
    ‖(z-y) (past p e)-v‖ ≤ fluxLoss p e a * (28*‖v‖ + 56*packetCost p a d w) := by
  have hm := h.recovery hv hp
  have hi := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add ((z-y) (past p e)) v) h.box.loss_nn
  linarith only [hm,hi,mul_le_mul_of_nonneg_right hs (norm_nonneg ((z-y) (past p e)-v))]

end Echo

end FoldManifolds

