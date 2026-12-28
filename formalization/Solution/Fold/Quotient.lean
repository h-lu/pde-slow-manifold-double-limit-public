module
public import Solution.Fold.FactorIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds and Lipschitz continuity of the positive quadratic factor
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace FoldPlan
variable (h : FoldPlan d) {a a' t t' : ℝ} {z z' : W} {n : ℕ}

variable {s s' : ℝ}

theorem quotient_bounds (hz : ‖z‖ < h.rad) (hs : |h.af n z-s| < d.A) :
    h.quotient n z s ∈ Icc (h.c/2) (h.C/2) := by
  have hi := h.integrable_bending hz hs
  have hc (c : ℝ) : IntervalIntegrable (fun t => (1-t)*c) volume 0 1 :=
    (show Continuous (fun t : ℝ => (1-t)*c) by fun_prop).intervalIntegrable _ _
  rw [mem_Icc,← weighted_constant_integral,← weighted_constant_integral h.C]
  refine ⟨intervalIntegral.integral_mono_on zero_le_one (hc _) hi (fun t ht => ?_),
    intervalIntegral.integral_mono_on zero_le_one hi (hc _) (fun t ht => ?_)⟩
  · exact mul_le_mul_of_nonneg_left (h.curvature n _ (h.between hz hs ht) z hz) (sub_nonneg.mpr ht.2)
  · have hu := (h.jets n).horizontal.horizontal.norm_le (h.inside (h.between hz hs ht) hz)
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) (sub_nonneg.mpr ht.2)

theorem strict (n : ℕ) (hz : ‖z‖ < h.rad) (ha : |a| < d.A) (hne : a ≠ h.af n z) :
    h.level n z < d.B n (par a z) := by
  have hs : |h.af n z-(h.af n z-a)| < d.A := by rwa [sub_sub_cancel]
  have he := h.factorization hz hs
  rw [sub_sub_cancel] at he
  rw [← sub_pos,he]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
    ((half_pos h.cpos).trans_le (h.quotient_bounds hz hs).1)

def bendLip := h.C * (h.C/h.c+1)

theorem bendLip_pos : 0 < h.bendLip := by
  have hc := h.cpos
  have hC := h.pos
  unfold bendLip; positivity

theorem segment_distance (n : ℕ) (hz : ‖z‖ < h.rad) (hz' : ‖z'‖ < h.rad)
    (s s' : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖par (h.af n z-t*s) z - par (h.af n z'-t*s') z'‖ ≤
      (h.C/h.c+1)*(|s-s'|+‖z-z'‖) := by
  rw [par_sub]
  have ht' : |t*(s-s')| ≤ |s-s'| := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  refine (norm_par_le _ _).trans ?_
  rw [sub_sub_sub_comm,← mul_sub]
  have hr := (abs_sub _ _).trans (add_le_add (h.af_lipschitz n hz hz') ht')
  linarith [mul_nonneg (div_nonneg h.pos.le h.cpos.le) (abs_nonneg (s-s'))]

theorem quotient_lipschitz (hz : ‖z‖ < h.rad) (hz' : ‖z'‖ < h.rad)
    (hs : |h.af n z-s| < d.A) (hs' : |h.af n z'-s'| < d.A) :
    |h.quotient n z s-h.quotient n z' s'| ≤ h.bendLip*(|s-s'|+‖z-z'‖) := by
  unfold quotient
  rw [← Real.norm_eq_abs,← intervalIntegral.integral_sub
    (h.integrable_bending hz hs) (h.integrable_bending hz' hs')]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := h.bendLip*(|s-s'|+‖z-z'‖)) (fun t ht => ?_)).trans (by simp)
  have ht' : t ∈ Icc (0:ℝ) 1 := by
    rw [← uIcc_of_le zero_le_one]; exact uIoc_subset_uIcc ht
  have he := (h.jets n).horizontal.horizontal.diff (meanDomain_convex _ _)
    (h.inside (h.between hz' hs' ht') hz') (h.inside (h.between hz hs ht') hz)
  rw [bending,bending,← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'.2),
    bendLip,mul_assoc]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht'.1)).trans
    (he.trans (mul_le_mul_of_nonneg_left (h.segment_distance n hz hz' _ _ ht') h.pos.le))

end FoldPlan

end FoldManifolds
