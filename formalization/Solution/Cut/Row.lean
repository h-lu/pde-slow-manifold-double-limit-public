module
public import Solution.Cut.Radial
public import Solution.Dynamics.CutBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The row derivative and a summable majorant on the active prefixes
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s t e : ℝ} {n j l : ℕ} {x y z : X}

def activeMask (p : Data) := mask {p with d := 2*p.d}

theorem activeMask_nn (p : Data) (x : X) (j : ℕ) : 0 ≤ activeMask p x j :=
  mask_nonneg _ _ _

theorem activeMask_bound (hd : 0 < p.d) (x : X) : ‖activeMask p x‖ ≤ 4*p.d :=
  (norm_mask (p := {p with d := 2*p.d}) (by change 0 < 2*p.d; positivity) x).trans_eq
    (by change 2*(2*p.d) = _; ring)

theorem activeMask_eq (hx : ‖P (j+1) x‖ < 2*(2*p.d)) :
    activeMask p x j = |x j| := by rw [activeMask,mask_apply,ite_eq_left hx]

def prefixSlope (p : Data) (x z : X) (j : ℕ) :=
  radialSlope p (P (j+1) x) (P (j+1) z)

theorem prefixSlope_zero (hχ : Cutoff p.χ) (hd : 0 < p.d)
    (hx : 2*(2*p.d) ≤ ‖P (j+1) x‖) (z : X) :
    prefixSlope p x z j = 0 := by
  have ht := radialCut_off hχ hd (show 2*p.d < ‖P (j+1) x‖ by linarith)
  unfold prefixSlope radialSlope
  rw [ht.fderiv_eq,show fderiv ℝ (0 : X → ℝ) (P (j+1) x) = 0 by simp]
  rfl

def cutRowD (p : Data) (x : X) (j : ℕ) : X →L[ℝ] ℝ :=
  rowFactor p x j • coeffCL j + x j • ((radialSlope p (P (j+1) x)).comp (projectionCL (j+1)))

theorem cutRowD_apply (p : Data) (x z : X) (j : ℕ) :
    cutRowD p x j z = rowFactor p x j * z j + x j * prefixSlope p x z j := rfl

theorem cutRowD_spec (hχ : Cutoff p.χ) (x : X) (j : ℕ) :
    HasFDerivAt (fun y => cut p y j) (cutRowD p x j) x := by
  have hf := ((radialCut_smooth hχ).differentiable (by simp) (P (j+1) x)).hasFDerivAt
  have hg := hf.comp x (projectionCL (j+1)).hasFDerivAt
  have hi := (coeffCL j).hasFDerivAt.mul hg
  simpa only [cut_apply p hχ,cutRowD,radialSlope,Function.comp_apply,
    projectionCL_apply,coeffCL_apply,rowFactor,radialCut,add_comm] using! hi

variable (h : RadialBound p M)
include h

theorem prefixSlope_bound (x z : X) (j : ℕ) :
    |prefixSlope p x z j| ≤ M*‖P (j+1) z‖ :=
  Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_of_opNorm_le _
    (JetBounds.derivative h |>.norm_le (mem_univ _)) _

theorem prefixSlope_diff (x y z : X) (j : ℕ) :
    |prefixSlope p x z j - prefixSlope p y z j| ≤ M*‖P (j+1) (x-y)‖*‖P (j+1) z‖ := by
  have ht := (JetBounds.derivative h).diff convex_univ (mem_univ (P (j+1) y))
    (mem_univ (P (j+1) x))
  rw [P_sub,← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_of_opNorm_le _ ht _

theorem cutRowD_bound (hχ : Cutoff p.χ) (hd : 0 < p.d) (x z : X) (j : ℕ) :
    |cutRowD p x j z| ≤ |z j| + M*‖z‖*activeMask p x j := by
  have hm := JetBounds.nn h
  rw [cutRowD_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (rowFactor_range hχ x j).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (rowFactor_range hχ x j).2
  rcases lt_or_ge ‖P (j+1) x‖ (2*(2*p.d)) with hx|hx
  · rw [abs_mul,mul_comm,activeMask_eq hx]
    exact mul_le_mul_of_nonneg_right ((prefixSlope_bound h x z j).trans
      (mul_le_mul_of_nonneg_left (norm_P_le _ _) hm)) (abs_nonneg _)
  rw [prefixSlope_zero hχ hd hx,mul_zero,abs_zero]
  exact mul_nonneg (by positivity) (activeMask_nn _ _ _)

end FoldManifolds

