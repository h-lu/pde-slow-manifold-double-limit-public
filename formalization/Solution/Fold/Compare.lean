module
public import Solution.Fold.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing square-root coordinates over different slow fields
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem sqrt_lip_floor {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ (Real.sqrt m)⁻¹ * |a-b| := by
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hm)]
  have he : Real.sqrt m ≤ Real.sqrt a + Real.sqrt b :=
    (Real.sqrt_le_sqrt ha).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  refine (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans_eq ?_
  rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)),
    ← abs_mul,← sq_sub_sq,Real.sq_sqrt (hm.le.trans ha),Real.sq_sqrt (hm.le.trans hb)]

theorem reciprocal_lip_floor {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |a⁻¹ - b⁻¹| ≤ (m*m)⁻¹ * |a-b| := by
  have hp := hm.trans_le ha
  have hq := hm.trans_le hb
  rw [inv_sub_inv hp.ne' hq.ne',abs_div,abs_sub_comm b,abs_of_pos (mul_pos hp hq),
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hm hm)
    (mul_le_mul ha hb hm.le hp.le)

variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace FoldPlan
variable (h : FoldPlan d) {a a' t t' : ℝ} {z z' : W} {n : ℕ}

variable {s T : ℝ}

def sqrtCost := (Real.sqrt (h.c/2))⁻¹ * h.bendLip

theorem sqrtCost_pos : 0 < h.sqrtCost :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (half_pos h.cpos))) h.bendLip_pos

theorem sqrt_quotient_difference (hz : ‖z‖ < h.rad) (hz' : ‖z'‖ < h.rad)
    (hs : |h.af n z-s| < d.A) (ht : |h.af n z'-t| < d.A) :
    |Real.sqrt (h.quotient n z s) - Real.sqrt (h.quotient n z' t)| ≤
      h.sqrtCost * (|s-t| + ‖z-z'‖) := by
  rw [sqrtCost,mul_assoc]
  exact (sqrt_lip_floor (half_pos h.cpos) (h.quotient_bounds hz hs).1
    (h.quotient_bounds hz' ht).1).trans (mul_le_mul_of_nonneg_left
      (h.quotient_lipschitz hz hz' hs ht) (inv_nonneg.mpr (Real.sqrt_nonneg _)))

theorem distance_field (hz : ‖z‖ < h.rad) (hz' : ‖z'‖ < h.rad)
    (hT : |h.af n z|+T < d.A) (hT' : |h.af n z'|+T < d.A) (ht : t ∈ Icc 0 T) :
    |h.distanceHeight n z t - h.distanceHeight n z' t| ≤ d.A*h.sqrtCost*‖z-z'‖ := by
  have he := h.sqrt_quotient_difference hz hz' (h.in_range hT ht) (h.in_range hT' ht)
  rw [sub_self,abs_zero,zero_add] at he
  rw [h.distance_formula hz (h.in_range hT ht) ht.1,
    h.distance_formula hz' (h.in_range hT' ht) ht.1,← mul_sub,abs_mul,
    abs_of_nonneg ht.1,mul_assoc]
  exact mul_le_mul (by linarith [abs_nonneg (h.af n z),ht.2]) he (abs_nonneg _) d.apos.le

theorem distance_inverse (hz : ‖z‖ < h.rad) (hT : |h.af n z|+T < d.A)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |s-t| ≤ h.distanceCost*|h.distanceHeight n z s-h.distanceHeight n z t| := by
  rcases le_total t s with hle|hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (h.distance_lower hz hT ht hs hle).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) h.distanceCost_pos.le)
  · rw [abs_sub_comm s,abs_sub_comm (h.distanceHeight n z s),abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (h.distance_lower hz hT hs ht hle).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) h.distanceCost_pos.le)

end FoldPlan

end FoldManifolds
