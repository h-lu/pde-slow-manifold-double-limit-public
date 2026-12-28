module
public import Solution.Rotation.Functional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An inverse loss certified without a choice of singular vectors
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {A B P P' Q Q' : Col} {L : E →L[ℝ] ℝ} {V : E} {v w : D}
  {x y : E} {η δ σ a b c C K d r s u m τ χ : ℝ}

theorem Split.dagger_residual (h : Split Q) (P : Col) (x : E) :
    ‖dagger P (x-proj Q x)‖ ≤ ‖dagger P-dagger Q‖ * ‖x‖ := by
  have hi := (dagger P-dagger Q).le_opNorm (x-proj Q x)
  rw [sub_apply,show dagger Q (x-proj Q x) = 0 by rw [map_sub,h.dagger_proj,sub_self],
    sub_zero] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (h.residual_le _) (norm_nonneg _))

theorem inverse_ratio (hP : Split P) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hi : c*‖dagger P‖ ≤ ‖dagger P-dagger Q‖) : c/2 ≤ drel (dagger P) (dagger Q) := by
  rw [drel,div_le_div_iff₀ (by norm_num) (hP.inverse_pos.trans_le (le_max_left _ _))]
  have hm : max ‖dagger P‖ ‖dagger Q‖ ≤ ‖dagger P‖ + ‖dagger P-dagger Q‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _))
      (by have ht := norm_le_norm_sub_add (dagger Q) (dagger P)
          rw [norm_sub_rev] at ht
          exact ht.trans_eq (add_comm _ _))
  refine (mul_le_mul_of_nonneg_left hm hc).trans ?_
  linarith only [hi,mul_le_mul_of_nonneg_right hc' (norm_nonneg (dagger P-dagger Q))]

namespace Detector
variable (h : Detector P L c C)
include h

theorem lost_inverse (hQ : Split Q) (hη : η ∈ Icc 0 (1/2))
    (hl : ∀ v, ‖L (Q v)‖ ≤ η*‖L‖*‖Q v‖) : c/(4*C) ≤ drel (dagger P) (dagger Q) := by
  have hC := zero_lt_one.trans_le h.cost
  have hp := h.split.inverse_pos
  have he := hη.1
  have hi : ‖L‖ ≤ C*‖dagger P-dagger Q‖ / ‖dagger P‖ + η*‖L‖ := by
    refine L.opNorm_le_bound (by positivity) fun x => ?_
    rw [add_mul]
    have hx := norm_le_norm_sub_add (L x) (L (proj Q x))
    rw [← map_sub] at hx
    refine hx.trans (add_le_add ?_
      ((hl _).trans (mul_le_mul_of_nonneg_left (hQ.proj_le x) (by positivity))))
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_assoc]
    exact (h.follows _).trans (mul_le_mul_of_nonneg_left (hQ.dagger_residual _ x) hC.le)
  have h₀ : ‖L‖/2 ≤ C*‖dagger P-dagger Q‖ / ‖dagger P‖ := by
    linarith only [hi,mul_le_mul_of_nonneg_right hη.2 (norm_nonneg L)]
  have h₁ : c/(2*C)*‖dagger P‖ ≤ ‖dagger P-dagger Q‖ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ hp).mp h₀,mul_le_mul_of_nonneg_right h.size hp.le]
  have hc := h.lower
  rw [show c/(4*C) = c/(2*C)/2 by ring]
  exact inverse_ratio h.split (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith [h.size,h.bound])) h₁

end Detector

end FoldManifolds

