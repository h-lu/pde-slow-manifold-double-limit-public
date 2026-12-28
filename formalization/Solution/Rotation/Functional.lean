module
public import Solution.Tangent.Stability
public import Solution.Tangent.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A functional detecting a lost direction of the inverse
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {A B P P' Q Q' : Col} {L : E →L[ℝ] ℝ} {V : E} {v w : D}
  {x y : E} {η δ σ a b c C K d r s u m τ χ : ℝ}

theorem Split.dagger_proj (h : Split P) (x : E) : dagger P (proj P x) = dagger P x :=
  h.left _

theorem Split.inverse_pos (h : Split P) : 0 < ‖dagger P‖ := norm_pos_iff.mpr h.2.1

/-- Scaling by the inverse norm keeps the lower estimate dimension free. -/
structure Detector (P : Col) (L : E →L[ℝ] ℝ) (c C : ℝ) : Prop where
  split : Split P
  lower : 0 < c
  cost : 1 ≤ C
  size : c ≤ ‖L‖
  follows : ∀ x, ‖L x‖ * ‖dagger P‖ ≤ C * ‖dagger P x‖

namespace Detector
variable (h : Detector P L c C)
include h

theorem positive : 0 < ‖L‖ := h.lower.trans_le h.size

theorem bound : ‖L‖ ≤ C := by
  refine L.opNorm_le_bound (zero_le_one.trans h.cost) fun x => ?_
  apply (mul_le_mul_iff_left₀ h.split.inverse_pos).mp
  exact (h.follows x).trans ((mul_le_mul_of_nonneg_left
    ((dagger P).le_opNorm x) (zero_le_one.trans h.cost)).trans_eq (by ring))

theorem projected (x : E) : L (proj P x) = L x := by
  have hi := h.follows (proj P x-x)
  rw [map_sub,map_sub,h.split.dagger_proj,sub_self,norm_zero,mul_zero] at hi
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left hi h.split.inverse_pos))

theorem lost_gap (hQ : Split Q) (hη : 0 ≤ η)
    (hl : ∀ v, ‖L (Q v)‖ ≤ η*‖L‖*‖Q v‖) : 1-η ≤ ‖proj P-proj Q‖ := by
  have hi : ‖L‖ ≤ ‖L‖*‖proj P-proj Q‖ + η*‖L‖ := by
    refine L.opNorm_le_bound (by positivity) fun x => ?_
    rw [add_mul,mul_assoc]
    have hx : L x = L ((proj P-proj Q) x) + L (proj Q x) := by
      rw [sub_apply,map_sub,h.projected,sub_add_cancel]
    rw [hx]
    exact (norm_add_le _ _).trans (add_le_add ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((proj P-proj Q).le_opNorm x) (norm_nonneg _)))
      ((hl _).trans (mul_le_mul_of_nonneg_left (hQ.proj_le x) (by positivity))))
  apply (mul_le_mul_iff_right₀ h.positive).mp
  linarith

end Detector

end FoldManifolds

