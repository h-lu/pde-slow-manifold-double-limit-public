module
public import Solution.Continuation.Green
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The residual equation for two arbitrary arguments of the fixed point map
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

theorem incForce_sub (p : Data) (n : ℕ) (e τ : ℝ) (j : ℕ) (t : ℝ) (z x y : E) :
    incForce p n e τ j t z x - incForce p n e τ j t z y =
      incForce p n e τ j t (z+(tilt p e τ j t)⁻¹ • y) (x-y) := by
  rw [incForce,incForce,incForce,← smul_sub,sub_sub_sub_cancel_right,add_assoc,
    ← smul_add,add_sub_cancel]

include h he g₀ hn

theorem ForceJets.bandMap_difference (hτ : τ ∈ stepInterval p e)
    (hz : ContinuousOn Z (stepInterval p e)) (hz' : ∀ t ∈ stepInterval p e, fluc n (Z t))
    (a θ : ℝ) (v w : StepPath p e) :
    let T := bandMap g₀.span n τ j Z a
    let d := resolventMap T θ v - resolventMap T θ w
    ∃ F W : Path, Continuous F ∧ ContinuousOn W (stepInterval p e) ∧
      (∀ t ∈ stepInterval p e, fluc n (W t)) ∧ ∀ t : stepInterval p e,
        let X := mixedInverse p e τ j 0 F t.val
        (v-w) t = d t + X ∧ F t.val = θ • incForce p n e τ j t.val (W t.val)
          (X + projectFluc n (d t)) := by
  intro T d
  let B := fun v => incrementRhs p n e τ j (pathOf p e Z) (projectedPath p e n v)
  let F := extendPath g₀.span (θ • (B v - B w))
  let P := extendPath g₀.span (projectedPath p e n w)
  let W := fun t => Z t + (tilt p e τ j t)⁻¹ • P t
  have hP (t : stepInterval p e) : P t.val = projectFluc n (w t) := by
    simp only [P,extendPath,projIcc_of_mem g₀.span t.property,projectedPath_apply]
  have hp (t) (ht : t ∈ stepInterval p e) : fluc n (W t) := by
    refine (hz' _ ht).add (fluc.smul ?_ _)
    rw [hP ⟨t,ht⟩]
    exact projectFluc_fluc _ _
  refine ⟨F,W,extendPath_continuous _ _,hz.add
    (((tilt_continuous _ _ _ _).inv₀ (fun t => (tilt_pos _ _ _ _ _).ne')).smul
      (extendPath_continuous _ _)).continuousOn,hp,fun t => ?_⟩
  let A := θ • (T v - T w)
  have hA : A = mixedCL g₀.span g₀.zero τ j (0,θ • (B v - B w)) := by
    unfold A T
    rw [h.bandMap_formula he g₀ hz,h.bandMap_formula he g₀ hz,← map_sub,← map_smul,
      Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero]
  have hX : A t = mixedInverse p e τ j 0 F t.val := by
    rw [hA,mixedCL_apply]
  have h₁ : v-w = d + A := by
    unfold d resolventMap A
    rw [sub_sub_sub_comm,smul_sub,sub_add_cancel]
  have h₂ : projectFluc n (A t) = A t := by
    have hT (v) : projectedPath p e n (T v) = T v :=
      h.mixMap_projection he hτ g₀.row hn hz a _
    have h₀ : projectedPath p e n A = A := by unfold A; rw [map_smul,map_sub,hT,hT]
    exact DFunLike.congr_fun h₀ t
  dsimp only
  refine ⟨by rw [← hX,h₁,ContinuousMap.add_apply],?_⟩
  have h₃ (v : StepPath p e) : B v t =
      incForce p n e τ j t.val (Z t.val) (projectFluc n (v t)) := by
    simp only [B,incrementRhs,conjugate_apply,ContinuousMap.sub_apply,h.pathRhs_apply he,
      ContinuousMap.add_apply,pathOf_apply hz,neg_mul,Real.exp_neg,incForce,tilt,projectedPath_apply]
  simp only [F,extendPath,projIcc_of_mem g₀.span t.property,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,h₃,incForce_sub,← map_sub,W,hP]
  rw [← ContinuousMap.sub_apply,h₁,ContinuousMap.add_apply,map_add,h₂,add_comm (projectFluc _ _),hX]

end FoldManifolds
