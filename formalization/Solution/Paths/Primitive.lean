module
public import Solution.Paths.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A moving scalar integral as a joint C¹ map
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H D τ t a : ℝ}
  {Z Y F G : Path} {v w : StepPath p e}

variable (hs : past p e ≤ last p e) (j : ℕ)

def readSlow (v : StepPath p e) (t : ℝ) := (extendPath hs v t).snd j

theorem readSlow_continuous (v : StepPath p e) : Continuous (readSlow hs j v) :=
  (slowRow j).continuous.comp (extendPath_continuous hs v)

theorem readSlow_norm (v : StepPath p e) (t : ℝ) : ‖readSlow hs j v t‖ ≤ ‖v‖ :=
  (Real.norm_eq_abs _).trans_le ((coord_le _ _).trans
    ((WithLp.norm_snd_le _ (extendPath hs v t)).trans (v.norm_coe_le_norm _)))

def readIntegral (t : ℝ) : StepPath p e →L[ℝ] ℝ := by
  let T : StepPath p e →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ r in 0..t, readSlow hs j v r
      map_add' := fun v w =>
        intervalIntegral.integral_add ((readSlow_continuous hs j v).intervalIntegrable 0 t)
          ((readSlow_continuous hs j w).intervalIntegrable 0 t)
      map_smul' := fun r v => intervalIntegral.integral_smul r (readSlow hs j v) }
  exact T.mkContinuous |t-0| (fun v => (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := readSlow hs j v) (a := 0) (b := t) (fun x _ => readSlow_norm hs j v x)).trans_eq
      (mul_comm _ _))

theorem readIntegral_apply (t : ℝ) (v : StepPath p e) :
    readIntegral hs j t v = ∫ r in 0..t, readSlow hs j v r := rfl

theorem readIntegral_continuous : Continuous (readIntegral hs j) := by
  suffices LipschitzWith 1 (readIntegral hs j) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul,Real.norm_eq_abs]
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
  have hv := readSlow_continuous hs j v
  rw [sub_apply,readIntegral_apply,readIntegral_apply,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hv.intervalIntegrable 0 y) (hv.intervalIntegrable y x),add_sub_cancel_left,mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => readSlow_norm hs j v r

theorem readIntegral_smooth : ContDiff ℝ 1
    (fun z : ℝ × StepPath p e => readIntegral hs j z.1 z.2) := by
  have hc : Continuous (fun z : ℝ × StepPath p e => readSlow hs j z.2 z.1) :=
    (slowRow j).continuous.comp (continuous_snd.eval (continuous_projIcc.comp continuous_fst))
  refine contDiff_iff_contDiffAt.mpr fun x => parameter_smooth isOpen_univ (mem_univ x)
    ?_ (fun z _ => (readIntegral hs j z.1).hasFDerivAt) hc.continuousOn
    ((readIntegral_continuous hs j).comp continuous_fst).continuousOn
  intro z _
  have hr := readSlow_continuous hs j z.2
  exact intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable 0 z.1)
    hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt

end FoldManifolds

