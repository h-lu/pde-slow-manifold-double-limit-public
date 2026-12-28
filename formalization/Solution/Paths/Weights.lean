module
public import Solution.Paths.Green
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth exponential conjugation on the fixed time interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H D τ t a : ℝ}
  {Z Y F G : Path} {v w : StepPath p e}

def reweightCL (s u a : ℝ) : OnTime s u →L[ℝ] OnTime s u := by
  let L : OnTime s u →ₗ[ℝ] OnTime s u :=
    { toFun := reweight a
      map_add' := fun x y => ContinuousMap.ext fun t => smul_add (Real.exp (a*t.val)) (x t) (y t)
      map_smul' := fun r x => ContinuousMap.ext fun t => smul_comm (Real.exp (a*t.val)) r (x t) }
  refine L.mkContinuous (Real.exp (|a| *(|s|+|u|))) fun x =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖Real.exp (a*t.val) • x t‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (x.norm_coe_le_norm _) (norm_nonneg _) (Real.exp_pos _).le
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [t.property.1,neg_le_abs s,abs_nonneg u],
      by linarith [t.property.2,le_abs_self u,abs_nonneg s]⟩) (abs_nonneg _)

def conjugate (p : Data) (e a τ : ℝ) (v : StepPath p e) :=
  Real.exp (-(a*τ)) • reweightCL (past p e) (last p e) a v

theorem conjugate_apply (a τ : ℝ) (v : StepPath p e) (t : stepInterval p e) :
    conjugate p e a τ v t = Real.exp (a*(t.val-τ)) • v t := by
  change Real.exp (-(a*τ)) • Real.exp (a*t.val) • v t = _
  rw [smul_smul,← Real.exp_add,mul_sub,neg_add_eq_sub]

theorem conjugate_inverse (j : ℕ) (τ : ℝ) (v : StepPath p e) (t : stepInterval p e) :
    conjugate p e (-slowRate p e j) τ v t = (tilt p e τ j t.val)⁻¹ • v t := by
  rw [conjugate_apply,neg_mul,Real.exp_neg]; rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
  {T X₀ : V → ℝ} {B W₀ : V → StepPath p e}

theorem conjugate_smooth (ht : ContDiffAt ℝ 1 T x) (hw : ContDiffAt ℝ 1 W₀ x) (a : ℝ) :
    ContDiffAt ℝ 1 (fun z => conjugate p e a (T z) (W₀ z)) x :=
  (contDiffAt_const.mul ht).neg.exp.smul
    ((reweightCL _ _ a).contDiff.contDiffAt.comp x hw)

def incrementRhs (p : Data) (n : ℕ) (e τ : ℝ) (j : ℕ)
    (w v : StepPath p e) : StepPath p e :=
  conjugate p e (slowRate p e j) τ
    (pathRhs p n e (w + conjugate p e (-slowRate p e j) τ v) - pathRhs p n e w)

theorem ForceJets.incrementRhs_smooth (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (he' : e ≤ 1) (ht : ContDiffAt ℝ 1 T x) (hb : ContDiffAt ℝ 1 B x)
    (hw : ContDiffAt ℝ 1 W₀ x) (n j : ℕ) :
    ContDiffAt ℝ 1 (fun z => incrementRhs p n e (T z) j (B z) (W₀ z)) x := by
  have hc := h.pathRhs_smooth he he' n
  exact conjugate_smooth ht ((hc.contDiffAt.comp x
    (hb.add (conjugate_smooth ht hw (-slowRate p e j)))).sub (hc.contDiffAt.comp x hb)) _

theorem ForceJets.incrementRhs_ext (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hs : past p e ≤ last p e) (hz : ContinuousOn Z (stepInterval p e)) (n : ℕ)
    (τ : ℝ) (j : ℕ) (v : StepPath p e) :
    extendPath hs (incrementRhs p n e τ j (pathOf p e Z) v) =
      stepForcing hs n τ j Z v := by
  funext r
  simp only [extendPath,incrementRhs,conjugate_apply,ContinuousMap.sub_apply,h.pathRhs_apply he,
    ContinuousMap.add_apply,pathOf_apply hz,neg_mul,Real.exp_neg,stepForcing,clippedForcing,
    incForce,tilt]

end FoldManifolds
