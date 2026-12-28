module
public import Solution.Continuation.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear norm bound at a moving observation time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}
variable {U₀ : ℝ}
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g₀ : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D₀)
  (hr : DiagonalTest p n e j (D₀^6)) (hn : keeps n j)

theorem BandGate.zero {D : ℝ} (g : BandGate p e j L R H D) : 0 ∈ stepInterval p e :=
  g.observe (left_mem_Icc.mpr (by have := g.entry; have := g.ep; unfold horizon; positivity))

def mixedCL (hs : past p e ≤ last p e) (h₀ : 0 ∈ stepInterval p e) (τ : ℝ) (j : ℕ) :
    ℝ × StepPath p e →L[ℝ] StepPath p e :=
  let P := ContinuousLinearMap.snd ℝ ℝ (StepPath p e)
  greenCL hs j h₀ ∘L
    ((ContinuousLinearMap.fst ℝ ℝ (StepPath p e) - readIntegral hs j τ ∘L P).prod P)

theorem mixedCL_apply (hs : past p e ≤ last p e) (h₀ : 0 ∈ stepInterval p e)
    (τ : ℝ) (j : ℕ) (a : ℝ) (v : StepPath p e) (t : stepInterval p e) :
    mixedCL hs h₀ τ j (a,v) t = mixedInverse p e τ j a (extendPath hs v) t.val :=
  shiftIntegral hs h₀ τ j a v t

include h he g₀

theorem ForceJets.bandMap_formula (hz : ContinuousOn Z (stepInterval p e)) (n : ℕ) (τ a : ℝ)
    (v : StepPath p e) :
    bandMap g₀.span n τ j Z a v = mixedCL g₀.span g₀.zero τ j
      (a,incrementRhs p n e τ j (pathOf p e Z) (projectedPath p e n v)) :=
  h.mixMap_formula he g₀.span g₀.zero hz n τ j a _

theorem ForceJets.bandMap_lip (hz : ContinuousOn Z (stepInterval p e)) (n : ℕ) (τ a : ℝ)
    (v w : StepPath p e) :
    ‖bandMap g₀.span n τ j Z a v - bandMap g₀.span n τ j Z a w‖ ≤
      ‖mixedCL g₀.span g₀.zero τ j‖ * forceLip p l b C * ‖v-w‖ := by
  rw [h.bandMap_formula he g₀ hz,h.bandMap_formula he g₀ hz,← map_sub,mul_assoc]
  apply le_trans (ContinuousLinearMap.le_opNorm _ _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hh := g₀.lip
  rw [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero]
  refine max_le (by positivity) ((ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_)
  simp only [ContinuousMap.sub_apply,incrementRhs,conjugate_apply,ContinuousMap.add_apply,
    h.pathRhs_apply he,pathOf_apply hz,neg_mul,Real.exp_neg]
  refine (h.inc_control he g₀ t.property n τ (Z t) _ _).1.trans ?_
  rw [projectedPath_apply,projectedPath_apply,← map_sub]
  exact mul_le_mul_of_nonneg_left ((projectFluc_norm _ _).trans
    ((v-w).norm_coe_le_norm t)) hh

end FoldManifolds

