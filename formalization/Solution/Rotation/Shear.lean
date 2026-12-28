module
public import Solution.Rotation.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection and relative inverse tests after a nearly rank-one rotation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {A B P P' Q Q' : Col} {L : E →L[ℝ] ℝ} {V : E} {v w : D}
  {x y : E} {η δ σ a b c C K d r s u m τ χ : ℝ}
namespace Shear
variable (h : Shear P Q L V χ m η)
include h

theorem flatten (v : D) : ‖L (Q v)‖ ≤ 3*η*‖L‖*‖Q v‖ := by
  let y := P v+(χ*L (P v)) • V
  have hp := h.tolerance.1
  have hx : L y = (1+χ*L V)*L (P v) := by
    unfold y
    rw [map_add,map_smul,smul_eq_mul]; ring
  have hi : ‖L y‖ ≤ η*‖L‖*(2*‖Q v‖) := by
    rw [hx,Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_right h.slope (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.volume v) (by positivity)
  have hu := (L.le_opNorm (Q v-y)).trans (mul_le_mul_of_nonneg_left (h.small v) (norm_nonneg _))
  rw [map_sub] at hu
  linarith only [hi,hu,norm_le_norm_sub_add (L (Q v)) (L y)]

theorem tests (hd : Detector P L c C) (hQ : Split Q) (hη : 3*η ≤ 1/2) :
    1-3*η ≤ score P Q .gap ∧ c/(4*C) ≤ score P Q .relative := by
  have he : 0 ≤ 3*η := mul_nonneg (by norm_num) h.tolerance.1.le
  exact ⟨hd.lost_gap hQ he h.flatten,hd.lost_inverse hQ ⟨he,hη⟩ h.flatten⟩

end Shear

end FoldManifolds

