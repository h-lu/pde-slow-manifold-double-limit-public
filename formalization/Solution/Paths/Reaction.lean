module
public import Solution.Paths.Parameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cutoff reaction is continuously differentiable on path space
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H D τ t a : ℝ}
  {Z Y F G : Path} {v w : StepPath p e}

def extendPath (hs : past p e ≤ last p e) (v : StepPath p e) : Path :=
  fun t => v (projIcc _ _ hs t)

theorem extendPath_continuous (hs : past p e ≤ last p e) (v : StepPath p e) :
    Continuous (extendPath hs v) := v.continuous.comp continuous_projIcc

theorem extendPath_mem (hs : past p e ≤ last p e) (v : StepPath p e)
    (ht : t ∈ stepInterval p e) : extendPath hs v t = v ⟨t,ht⟩ := by
  rw [extendPath,projIcc_of_mem hs ht]

def pathOf (p : Data) (e : ℝ) (Z : Path) : StepPath p e :=
  ContinuousMap.mkD (fun t => Z t.val) 0

theorem pathOf_apply (hz : ContinuousOn Z (stepInterval p e)) (t : stepInterval p e) :
    pathOf p e Z t = Z t.val := by
  unfold pathOf
  rw [ContinuousMap.mkD_of_continuous (show Continuous (fun t : stepInterval p e => Z t.val) from hz.domRestrict)]
  rfl

def pathRhs (p : Data) (n : ℕ) (e : ℝ) (v : StepPath p e) : StepPath p e :=
  ContinuousMap.mkD (fun t => cutForce p n e t.val (v t)) 0

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
include h he

theorem pathRhs_apply (n : ℕ) (v : StepPath p e) (t : stepInterval p e) :
    pathRhs p n e v t = cutForce p n e t.val (v t) := by
  have hc : Continuous (fun t : stepInterval p e => cutForce p n e t.val (v t)) :=
    by
      have hs := (h.interval he).le
      have h₁ := (h.eval_continuous he (extendPath_continuous hs v).continuousOn n).domRestrict
      refine h₁.congr (fun t => ?_)
      simp only [Set.domRestrict,evalForce,extendPath_mem _ _ t.property]
  rw [pathRhs,ContinuousMap.mkD_of_continuous hc]
  rfl

def pathJac (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b) (n : ℕ) (v : StepPath p e) :
    StepPath p e →L[ℝ] StepPath p e := by
  have hc : Continuous (fun t : stepInterval p e => rhsJac p n e t.val (v t)) :=
    by
      have hs := (h.interval he).le
      have h₁ := (h.jac_continuous he (extendPath_continuous hs v).continuousOn n).domRestrict
      refine h₁.congr (fun t => ?_)
      simp only [Set.domRestrict,extendPath_mem _ _ t.property]
  let L : StepPath p e →ₗ[ℝ] StepPath p e :=
    { toFun := fun w => ⟨fun t => rhsJac p n e t.val (v t) (0,w t),
        hc.clm_apply (continuous_const.prodMk w.continuous)⟩
      map_add' := fun a b => ContinuousMap.ext fun t => by
        change rhsJac _ _ _ _ _ (0,a t + b t) = _
        rw [show ((0:ℝ),a t + b t) = (0,a t) + (0,b t) by simp,map_add]; rfl
      map_smul' := fun r a => ContinuousMap.ext fun t => by
        change rhsJac _ _ _ _ _ (0,r • a t) = _
        rw [show ((0:ℝ),r • a t) = r • (0,a t) by simp,map_smul]; rfl }
  refine L.mkContinuous (forceLip p l b C) (fun w =>
    (ContinuousMap.norm_le _ (mul_nonneg h.lip_nonneg (norm_nonneg w))).mpr fun t => ?_)
  exact (h.lipschitz_field he t.property n (v t) (w t)).trans
    (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) h.lip_nonneg)

theorem pathJac_apply (n : ℕ) (v w : StepPath p e) (t : stepInterval p e) :
    h.pathJac he n v w t = rhsJac p n e t.val (v t) (0,w t) := rfl

variable (he' : e ≤ 1)
include he'

theorem pathJac_lip (n : ℕ) (v w : StepPath p e) :
    ‖h.pathJac he n v - h.pathJac he n w‖ ≤ 2*jacLip p l b C M*‖v-w‖ := by
  have := h.jacLip_nn
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  have hb := h.change_norm he he' t.property n (v t) (w t) (a t) 0
  rw [abs_zero,zero_add] at hb
  exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left ((v-w).norm_coe_le_norm t) (by positivity))
    (a.norm_coe_le_norm t) (norm_nonneg _) (by positivity))

theorem pathRhs_diff (n : ℕ) (v : StepPath p e) :
    HasFDerivAt (pathRhs p n e) (h.pathJac he n v) v := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have := h.jacLip_nn
  have ht : Tendsto (fun w => 2*jacLip p l b C M * ‖w-v‖) (𝓝 v) (𝓝 0) := by
    simpa using! ((continuous_id'.sub (continuous_const (y := v))).norm.const_mul
      (2*jacLip p l b C M)).tendsto v
  filter_upwards [ht.eventually (eventually_le_nhds hc)] with w hw
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  simp only [ContinuousMap.sub_apply,h.pathRhs_apply he,h.pathJac_apply he]
  refine (h.taylor he he' t.property n (v t) (w t)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg (w t-v t))
      ((w-v).norm_coe_le_norm t) 2) (by positivity)).trans ?_)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

theorem pathRhs_smooth (n : ℕ) : ContDiff ℝ 1 (pathRhs p n e) := by
  have hc : LipschitzWith ⟨2*jacLip p l b C M,mul_nonneg zero_le_two h.jacLip_nn⟩
      (h.pathJac he n) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm (h.pathJac he n v) _,dist_eq_norm v w]
    exact h.pathJac_lip he he' n v w
  exact contDiff_iff_contDiffAt.mpr fun v => contDiffAt_one_iff.mpr
    ⟨_,_,univ_mem,hc.continuous.continuousOn,fun w _ => h.pathRhs_diff he he' n w⟩

end ForceJets

end FoldManifolds
