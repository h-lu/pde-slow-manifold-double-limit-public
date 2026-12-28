module
public import Solution.Rotation.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A rank-one change with an error controlled by the size of the normal component
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {A B P P' Q Q' : Col} {L : E →L[ℝ] ℝ} {V : E} {v w : D}
  {x y : E} {η δ σ a b c C K d r s u m τ χ : ℝ}

structure Shear (P Q : Col) (L : E →L[ℝ] ℝ) (V : E) (χ m η : ℝ) : Prop where
  normal : ∀ v a, m*|a| ≤ ‖P v+a • V‖
  length : ‖V‖ ≤ 2
  margin : m ∈ Ioc 0 1
  tolerance : η ∈ Ioc 0 1
  slope : |1+χ * L V| ≤ η*‖L‖*(m*|χ|)
  remainder : ∀ v, ‖Q v-(P v+(χ*L (P v)) • V)‖ ≤ η*m/8*‖P v‖

namespace Shear
variable (h : Shear P Q L V χ m η)
include h

theorem model (v : D) :
    ‖P v+(χ*L (P v)) • V‖ ≤ ‖Q v‖ + η*m/8*‖P v‖ := by
  have hi := norm_le_norm_sub_add (P v+(χ*L (P v)) • V) (Q v)
  rw [norm_sub_rev,add_comm _ ‖Q v‖] at hi
  exact hi.trans (add_le_add_right (h.remainder v) _)

theorem raw (v : D) (a : ℝ) : m*‖P v‖ ≤ 3*‖P v+a • V‖ := by
  have hi : ‖P v‖ ≤ ‖P v+a • V‖+|a| *‖V‖ := by
    have hx := norm_sub_le (P v+a • V) (a • V)
    rwa [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at hx
  have hm := h.margin.1
  linarith only [mul_le_mul_of_nonneg_left hi hm.le,
    mul_le_mul_of_nonneg_right h.margin.2 (norm_nonneg (P v+a • V)),
    h.normal v a,mul_le_mul_of_nonneg_left h.length (mul_nonneg hm.le (abs_nonneg a))]

theorem source (v : D) : m*‖P v‖ ≤ 5*‖Q v‖ := by
  have hi := (h.raw v (χ*L (P v))).trans
    (mul_le_mul_of_nonneg_left (h.model v) (show (0:ℝ) ≤ 3 by norm_num))
  linarith only [hi,mul_le_mul_of_nonneg_right h.tolerance.2
    (mul_nonneg h.margin.1.le (norm_nonneg (P v))),norm_nonneg (Q v)]

theorem small (v : D) :
    ‖Q v-(P v+(χ*L (P v)) • V)‖ ≤ η*‖Q v‖ := by
  linarith only [h.remainder v,mul_le_mul_of_nonneg_left (h.source v) h.tolerance.1.le,
    mul_nonneg h.tolerance.1.le (norm_nonneg (Q v))]

theorem volume (v : D) : m*|χ| *|L (P v)| ≤ 2*‖Q v‖ := by
  rw [mul_assoc,← abs_mul]
  refine (h.normal v _).trans ?_
  have hi := norm_le_norm_sub_add (P v+(χ*L (P v)) • V) (Q v)
  rw [norm_sub_rev] at hi
  linarith only [hi,h.small v,mul_le_mul_of_nonneg_right h.tolerance.2 (norm_nonneg (Q v))]

end Shear

end FoldManifolds
