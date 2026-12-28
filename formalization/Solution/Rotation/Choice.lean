module
public import Solution.Rotation.Shear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sign and magnitude of the displacement are chosen before the omitted inputs
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {A B P P' Q Q' : Col} {L : E →L[ℝ] ℝ} {V : E} {v w : D}
  {x y : E} {η δ σ a b c C K d r s u m τ χ : ℝ}

theorem Detector.rotate (h : Detector P L c C) (hv : ‖V‖ ≤ 2) (hη : 0 < η)
    (hm : 0 < m) (ha : 1 ≤ a) (hs : 2 ≤ η*c*(m*a)) :
    ∃ χ : ℝ, |χ| ∈ Icc (1/(2*C)) a ∧ |1+χ*L V| ≤ η*‖L‖*(m*|χ|) := by
  have hC := zero_lt_one.trans_le h.cost
  have hp := zero_lt_one.trans_le ha
  by_cases hx : a*|L V| ≤ 1
  · refine ⟨a,?_,?_⟩
    · rw [abs_of_pos hp]
      exact ⟨((div_le_one (by positivity)).mpr (by linarith [h.cost])).trans ha,le_rfl⟩
    rw [abs_of_pos hp]
    have hi := abs_add_le 1 (a*L V)
    rw [abs_one,abs_mul,abs_of_pos hp] at hi
    refine hi.trans ((show 1+a*|L V| ≤ 2 by linarith).trans (hs.trans ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.size hη.le) (by positivity)
  have ht := lt_of_not_ge hx
  have hh : 0 < |L V| := pos_of_mul_pos_right (one_pos.trans ht) hp.le
  have hu : |L V| ≤ 2*C := by
    rw [← Real.norm_eq_abs,mul_comm]
    exact (L.le_opNorm V).trans (mul_le_mul h.bound hv (norm_nonneg _) hC.le)
  refine ⟨-1/L V,?_,?_⟩
  · rw [abs_div,abs_neg,abs_one]
    exact ⟨one_div_le_one_div_of_le hh hu,(div_le_iff₀ hh).mpr ht.le⟩
  rw [div_mul_cancel₀ _ (abs_pos.mp hh),add_neg_cancel,abs_zero]
  positivity

end FoldManifolds

