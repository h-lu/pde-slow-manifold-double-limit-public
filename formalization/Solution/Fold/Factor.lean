module
public import Solution.Fold.Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform positive factor in the square-root normal form
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {a b s t x x' : ℝ} {z z' : W} {n : ℕ} {v : X}

def factor (n : ℕ) (q : D) :=
  (Real.sqrt (h.quotient n q.snd (h.offset n q.fst q.snd)))⁻¹

theorem offset_inside (n : ℕ) (hz : ‖z‖ < h.Z₀) (hx : x ∈ Ico 0 (Real.sqrt h.H)) :
    |h.af n z - h.offset n x z| < d.A :=
  h.in_range (h.wide n hz) (h.inverse n hz hx).1

theorem scale_bounds (n : ℕ) (hz : ‖z‖ < h.Z₀) (hx : x ∈ Ico 0 (Real.sqrt h.H)) :
    Real.sqrt (h.quotient n z (h.offset n x z)) ∈
      Icc (Real.sqrt (h.c/2)) (Real.sqrt (h.C/2)) := by
  obtain ⟨hl,hu⟩ := h.quotient_bounds (hz.trans_le h.room.2) (h.offset_inside n hz hx)
  exact ⟨Real.sqrt_le_sqrt hl, Real.sqrt_le_sqrt hu⟩

theorem factor_bounds (n : ℕ) (hz : ‖z‖ < h.Z₀) (hx : x ∈ Ico 0 (Real.sqrt h.H)) :
    h.factor n (par x z) ∈ Icc (Real.sqrt (h.C/2))⁻¹ (Real.sqrt (h.c/2))⁻¹ := by
  obtain ⟨hl,hu⟩ := h.scale_bounds n hz hx
  have hp := Real.sqrt_pos.mpr (half_pos h.cpos)
  exact ⟨by simpa only [one_div] using! one_div_le_one_div_of_le (hp.trans_le hl) hu, by
      simpa only [one_div] using! one_div_le_one_div_of_le hp hl⟩

theorem offset_eq (n : ℕ) (hz : ‖z‖ < h.Z₀) (hx : x ∈ Ico 0 (Real.sqrt h.H)) :
    x*h.factor n (par x z) = h.offset n x z := by
  obtain ⟨hs,hi⟩ := h.inverse n hz hx
  rw [h.distance_formula (hz.trans_le h.room.2) (h.offset_inside n hz hx) hs.1] at hi
  have hp := (Real.sqrt_pos.mpr (half_pos h.cpos)).trans_le (h.scale_bounds n hz hx).1
  exact (congrArg (· * h.factor n (par x z)) hi.symm).trans (mul_inv_cancel_right₀ hp.ne' _)

def offsetCost := h.distanceCost*(1+d.A*h.sqrtCost)
def factorCost := (Real.sqrt (h.c/2)*Real.sqrt (h.c/2))⁻¹ * h.sqrtCost * (h.offsetCost+1)

theorem offsetCost_pos : 0 < h.offsetCost :=
  mul_pos h.distanceCost_pos (add_pos one_pos (mul_pos d.apos h.sqrtCost_pos))

theorem factorCost_pos : 0 < h.factorCost := by
  have hp := Real.sqrt_pos.mpr (half_pos h.cpos)
  exact mul_pos (mul_pos (inv_pos.mpr (mul_pos hp hp)) h.sqrtCost_pos) (add_pos h.offsetCost_pos one_pos)

theorem offset_diff (n : ℕ) (hz : ‖z‖ < h.Z₀) (hz' : ‖z'‖ < h.Z₀)
    (hx : x ∈ Ico 0 (Real.sqrt h.H)) (hx' : x' ∈ Ico 0 (Real.sqrt h.H)) :
    |h.offset n x z - h.offset n x' z'| ≤ h.offsetCost*‖par x z - par x' z'‖ := by
  rw [offsetCost,mul_assoc,add_mul,one_mul]
  apply (h.offset_lipschitz n hz hz' hx hx').trans
  apply mul_le_mul_of_nonneg_left _ h.distanceCost_pos.le
  rw [← Real.norm_eq_abs]
  exact add_le_add (WithLp.norm_fst_le _ (par x z - par x' z'))
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ (par x z - par x' z'))
      (mul_pos d.apos h.sqrtCost_pos).le)

theorem factor_diff (n : ℕ) (hz : ‖z‖ < h.Z₀) (hz' : ‖z'‖ < h.Z₀)
    (hx : x ∈ Ico 0 (Real.sqrt h.H)) (hx' : x' ∈ Ico 0 (Real.sqrt h.H)) :
    |h.factor n (par x z) - h.factor n (par x' z')| ≤ h.factorCost*‖par x z - par x' z'‖ := by
  have hp := Real.sqrt_pos.mpr (half_pos h.cpos)
  have he := reciprocal_lip_floor hp (h.scale_bounds n hz hx).1 (h.scale_bounds n hz' hx').1
  have hi := h.sqrt_quotient_difference (hz.trans_le h.room.2) (hz'.trans_le h.room.2)
    (h.offset_inside n hz hx) (h.offset_inside n hz' hx')
  rw [factorCost,mul_assoc,add_mul,one_mul,mul_assoc]
  refine he.trans (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left ?_ h.sqrtCost_pos.le)) (inv_pos.mpr (mul_pos hp hp)).le)
  exact add_le_add (h.offset_diff n hz hz' hx hx') (WithLp.norm_snd_le _ (par x z - par x' z'))

end BranchPlan

end FoldManifolds
