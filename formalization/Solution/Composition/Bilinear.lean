module
public import Solution.Composition.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bilinear multiplication operator in the stored field coordinates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data}

theorem mulX_comm (p : Data) (u v : X) : mulX p u v = mulX p v u := by
  unfold mulX
  congr 1
  funext j
  simp only [mode,atField,pt_fst,pt_snd,mul_comm (field p u _) (field p v _)]

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem mulX_add_left (u v w : X) :
    mulX p (u+v) w = mulX p u w + mulX p v w := by
  refine eq_of_coords fun j => ?_
  simp only [lp.coeFn_add,Pi.add_apply,mulX_apply p hh hL,productCoeff,field_add p hh hL,
    add_mul]
  rw [intervalIntegral.integral_add,add_div,mul_add]
  all_goals exact (((continuous_field p hh hL _).mul (continuous_field p hh hL _)).mul
    (continuous_basis p _)).intervalIntegrable _ _

theorem mulX_add_right (u v w : X) :
    mulX p u (v+w) = mulX p u v + mulX p u w := by
  rw [mulX_comm,mulX_add_left hh hL,mulX_comm p v,mulX_comm p w]

theorem mulX_smul_left (c : ℝ) (u v : X) : mulX p (c • u) v = c • mulX p u v := by
  refine eq_of_coords fun j => ?_
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mulX_apply p hh hL,productCoeff,
    field_smul p hh hL,mul_assoc,intervalIntegral.integral_const_mul]
  ring

theorem mulX_smul_right (c : ℝ) (u v : X) : mulX p u (c • v) = c • mulX p u v := by
  rw [mulX_comm,mulX_smul_left hh hL,mulX_comm p v]

def productCL (hh : 1/2 < p.h) (hL : 0 < p.L) : X →L[ℝ] X →L[ℝ] X :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (mulX p) (mulX_add_left hh hL)
    (mulX_smul_left hh hL) (mulX_add_right hh hL) (mulX_smul_right hh hL))
    (productScale p) (mulX_bound p hh hL)

@[simp] theorem productCL_apply (u v : X) : productCL hh hL u v = mulX p u v := rfl

theorem productCL_norm : ‖productCL hh hL‖ ≤ productScale p :=
  LinearMap.mkContinuous₂_norm_le _ (productScale_nonneg _) _

theorem mulX_lower {s : ℝ} (hs : s ∈ Icc (-p.h) p.h) (u v : X) :
    ‖lower p s (mulX p u v)‖ ≤ productScale p * ‖u‖ * ‖lower p s v‖ :=
  (mode_product_bound p hh hL hs u v).2


end FoldManifolds

