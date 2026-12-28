module
public import Solution.Frozen.Invariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent fast mean, slow fluctuation and slow mean variables
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


abbrev SpeedArg := D × ℝ

def speedDomain (A V Z : ℝ) : Set SpeedArg :=
  {x | |x.1.fst| ≤ A ∧ ‖x.1.snd‖ < Z ∧ |x.2| ≤ V}

def meanDomain (A Z : ℝ) : Set D := {x | |x.fst| < A ∧ ‖x.snd‖ < Z}

def assembleSlow : D × ℝ →L[ℝ] X :=
  (flatLI.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ D ℝ)) +
    (extLI.toContinuousLinearMap.comp (labelCL.comp (ContinuousLinearMap.fst ℝ D ℝ)))

def readMean : D × ℝ →L[ℝ] ℝ := timeCL.comp (ContinuousLinearMap.fst ℝ D ℝ)

def assemblePoint : D × ℝ →L[ℝ] D :=
  parTime.comp readMean + parLabel.comp assembleSlow

@[simp] theorem assembleSlow_apply (x : SpeedArg) :
    assembleSlow x = vOf x.2 x.1.snd := rfl

@[simp] theorem readMean_apply (x : SpeedArg) : readMean x = x.1.fst := rfl

@[simp] theorem assemblePoint_apply (x : SpeedArg) :
    assemblePoint x = par x.1.fst (vOf x.2 x.1.snd) := by
  change par x.1.fst 0 + par 0 (vOf x.2 x.1.snd) = _
  rw [par_add,zero_add,add_zero]

theorem speedDomain_convex (A V Z : ℝ) : Convex ℝ (speedDomain A V Z) := by
  have he : speedDomain A V Z = (readMean ⁻¹' closedBall 0 A) ∩
      ((labelCL ∘L ContinuousLinearMap.fst ℝ D ℝ) ⁻¹' ball 0 Z ∩
        (ContinuousLinearMap.snd ℝ D ℝ) ⁻¹' closedBall 0 V) := by
    ext x; simp [speedDomain,mem_closedBall,mem_ball,dist_eq_norm,Real.norm_eq_abs,labelCL]
  rw [he]
  exact ((convex_closedBall _ _).linear_preimage readMean.toLinearMap).inter
    (((convex_ball _ _).linear_preimage
      (labelCL ∘L ContinuousLinearMap.fst ℝ D ℝ).toLinearMap).inter
      ((convex_closedBall _ _).linear_preimage (ContinuousLinearMap.snd ℝ D ℝ).toLinearMap))

theorem meanDomain_eq (A Z : ℝ) :
    meanDomain A Z = (timeCL ⁻¹' ball 0 A) ∩ (labelCL ⁻¹' ball 0 Z) := by
  ext x; simp [meanDomain,mem_ball,dist_eq_norm,Real.norm_eq_abs,labelCL,timeCL]

theorem meanDomain_open (A Z : ℝ) : IsOpen (meanDomain A Z) := by
  rw [meanDomain_eq]
  exact (isOpen_ball.preimage timeCL.continuous).inter (isOpen_ball.preimage labelCL.continuous)

theorem meanDomain_convex (A Z : ℝ) : Convex ℝ (meanDomain A Z) := by
  rw [meanDomain_eq]
  exact ((convex_ball _ _).linear_preimage timeCL.toLinearMap).inter
    ((convex_ball _ _).linear_preimage labelCL.toLinearMap)

theorem assembleSlow_norm {x : SpeedArg} {A V Z : ℝ} (hx : x ∈ speedDomain A V Z) :
    ‖assembleSlow x‖ ≤ V+Z := by
  rw [assembleSlow_apply,vOf]
  exact (norm_add_le _ _).trans (by rw [norm_flat,norm_ext]; exact add_le_add hx.2.2 hx.2.1.le)

variable {p : Data} {K : ℝ}
namespace FrozenPlan

variable (d : FrozenPlan p K) {n : ℕ} {x : D} {a v : ℝ} {z : W} {w : X}

theorem assemble_mem : MapsTo assemblePoint (speedDomain d.A d.V d.Z) (slowPatch d.V₁ d.Z) := by
  intro y hy
  rw [assemblePoint_apply]
  exact slowPatch_label _ (hy.2.2.trans_lt d.vroom) hy.2.1

def state (n : ℕ) := d.point n ∘ assemblePoint

theorem state_formula (n : ℕ) :
    d.state n = (ptFast ∘ ((flatLI.toContinuousLinearMap ∘ readMean) + d.G n ∘ assemblePoint))
      + ptSlow ∘ assembleSlow := by
  funext y
  simp only [state,Function.comp_apply,point,Pi.add_apply,assemblePoint_apply,par_fst,
    par_snd,ptFast_apply,ptSlow_apply,pt_add,readMean_apply,assembleSlow_apply,add_zero,zero_add]
  rfl

theorem state_jets :
    ∃ M, ∀ n, JetBounds (speedDomain d.A d.V d.Z) 3 M (d.state n) := by
  let S := speedDomain d.A d.V d.Z
  have ha := JetBounds.clm (k := 3) (S := S) readMean d.apos.le
    (fun _ hy => by rw [Real.norm_eq_abs]; exact hy.1)
  have hv := JetBounds.clm (k := 3) (S := S) assembleSlow
    (add_nonneg d.vpos.le d.zpos.le) (fun _ hy => assembleSlow_norm hy)
  have h (n) := (((ha.map flatLI.toContinuousLinearMap).add
    ((d.graph_jets n).precomp assemblePoint d.assemble_mem)).map ptFast).add (hv.map ptSlow)
  simp_rw [state_formula]
  exact ⟨_,h⟩

end FrozenPlan

end FoldManifolds
