module
public import Solution.Entry.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on the fast field after inverting the physical label
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e K b C M R L t r δ d : ℝ} {k : Critical} {f : Frame}
  {S : Family} {g : W → W} {y z v w : W} {x : D} {a T c C₀ : ℝ}

def fullFast (n : ℕ) (f : Frame) := uEntry f ∘ clip n
def fullGraph (n : ℕ) (f : Frame) := fullFast n f ∘ f.inverse
def graphFactor (p : Data) (R : ℝ) :=
  (1+rootLip p) + ((1+rootCurvature p R)*(4/3)+rootLip p*(4/3))

theorem fullFast_eq (p : Data) (n : ℕ) (k : Critical) (f : Frame) :
    fullFast n f = fastChange p n k f + baseLift p n k := by
  ext1 w; simp only [fullFast,fastChange,baseLift,Function.comp_apply,Pi.add_apply,
    Pi.sub_apply,sub_add_cancel]

theorem difference_chain (A B : W →L[ℝ] X) (D : W →L[ℝ] W) :
    ‖A.comp D - B‖ ≤ ‖A-B‖*‖D‖ + ‖B‖*‖D - ContinuousLinearMap.id ℝ W‖ := by
  have he : A.comp D - B = (A-B).comp D + B.comp (D - ContinuousLinearMap.id ℝ W) := by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_id]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _))

namespace EntranceBounds
variable (h : EntranceBounds p n k f L) (hg : EntranceData p n k)
  (hs : RootStability p δ R) (hi : LabelInverse p.r (slowChange n f) f.inverse)
include h hg

theorem full_smooth (hw : ‖w‖ < p.r) : ContDiffAt ℝ 1 (fullFast n f) w := by
  rw [fullFast_eq p n k]
  exact (h.fast hw).1.add (baseLift_smooth hg (by linarith [h.radius]))

theorem full_deriv (hw : ‖w‖ < p.r) :
    ‖fderiv ℝ (fullFast n f) w - fderiv ℝ (baseLift p n k) w‖ ≤ L := by
  rw [fullFast_eq p n k,fderiv_add ((h.fast hw).1.differentiableAt one_ne_zero)
    ((baseLift_smooth hg (show ‖w‖ < 2*p.r by linarith [h.radius])).differentiableAt one_ne_zero),
    add_sub_cancel_right]
  exact h.fast_deriv hw

include hs

theorem full_lip (hw : ‖w‖ < p.r) (hv : ‖v‖ < p.r) :
    ‖fullFast n f w - fullFast n f v‖ ≤ (1+rootLip p)*‖w-v‖ := by
  refine (convex_ball (0:W) p.r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h.full_smooth hg (mem_ball_zero_iff.mp hz)).differentiableAt one_ne_zero)
    (fun z hz => ?_) (mem_ball_zero_iff.mpr hv) (mem_ball_zero_iff.mpr hw)
  have ha := mem_ball_zero_iff.mp hz
  exact (norm_le_norm_sub_add _ (fderiv ℝ (baseLift p n k) z)).trans
    (add_le_add ((h.full_deriv hg ha).trans (h.small.trans (by norm_num)))
      (hs.derivative_strong hg (by linarith [h.radius])))

include hi

theorem graph_deriv (hz : z ∈ inverseSet p.r (slowChange n f)) (hz' : ‖z‖ < p.r) :
    ‖fderiv ℝ (fullGraph n f) z - fderiv ℝ (baseLift p n k) z‖ ≤
      ((1+rootCurvature p R)*(4/3)+rootLip p*(4/3))*L := by
  have hw := hi.output _ hz
  have hw' : ‖f.inverse z‖ < 2*p.r := by linarith [h.radius]
  have hv : ‖z‖ < 2*p.r := by linarith [h.radius]
  have hd : ‖f.inverse z - z‖ ≤ L := by
    rw [hi.near hz,norm_neg]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h.slow hw).2
  have ha : ‖fderiv ℝ (fullFast n f) (f.inverse z) - fderiv ℝ (baseLift p n k) z‖ ≤
      (1+rootCurvature p R) * L := by
    rw [add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (baseLift p n k) (f.inverse z)) _).trans
      (add_le_add (h.full_deriv hg hw) ((hs.derivative_lip hg hw' hv).trans
        (mul_le_mul_of_nonneg_left hd hs.curvature)))
  rw [fullGraph,fderiv_comp _ ((h.full_smooth hg hw).differentiableAt one_ne_zero)
    ((hi.smooth z hz).differentiableAt one_ne_zero)]
  refine ((difference_chain _ _ _).trans (add_le_add
    (mul_le_mul ha (hi.derivative_bound hz) (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul (hs.derivative_strong hg hv)
      (hi.derivative_error hz (h.slow hw).1 (h.slow_deriv hw))
      (norm_nonneg _) (zero_le_one.trans hs.lip)))).trans_eq ?_
  ring

theorem graph_value (hz : z ∈ inverseSet p.r (slowChange n f)) (hz' : ‖z‖ < p.r) :
    ‖fullGraph n f z - baseLift p n k z‖ ≤ (1+rootLip p)*L := by
  have hw := hi.output _ hz
  have hv : ‖z‖ < 2*p.r := by linarith [h.radius]
  have hd : ‖f.inverse z - z‖ ≤ L := by
    rw [hi.near hz,norm_neg]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h.slow hw).2
  have hl := hs.lift_lip hg (show ‖f.inverse z‖ < 2*p.r by linarith [h.radius]) hv
    (s := p.h) ⟨by linarith [hs.order],le_rfl⟩
  rw [lower_self,lower_self,norm_ext] at hl
  rw [fullGraph,Function.comp_apply,fullFast_eq p n k,Pi.add_apply,add_sub_assoc,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (h.fast hw).2)
    (hl.trans (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hs.lip))))

end EntranceBounds


end FoldManifolds

