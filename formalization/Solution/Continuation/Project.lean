module
public import Solution.Continuation.Nonlinear
public import Solution.Continuation.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection onto the retained fluctuation space in the fixed point map
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}

def projectFluc (n : ℕ) : E →L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap ∘L
    ((projectionCL n ∘L fastCL).prod (removeCL ∘L projectionCL n ∘L slowCL))

theorem projectFluc_apply (n : ℕ) (x : E) :
    projectFluc n x = pt (P n x.fst) (Q (P n x.snd)) := rfl

theorem projectFluc_norm (n : ℕ) (x : E) : ‖projectFluc n x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_P_le _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_Q_le _).trans (norm_P_le _ _)) _)

theorem projectFluc_fluc (n : ℕ) (x : E) : fluc n (projectFluc n x) := by
  refine ⟨⟨P_idem _ _,eq_of_coords fun j => ?_⟩,?_⟩
  · by_cases h : keeps n j <;> simp [projectFluc_apply,P_apply,h,Q_apply]
  · simp [bMean,projectFluc_apply,Q_apply]

theorem fluc.project (hx : fluc n x) : projectFluc n x = x := by
  refine pt_ext hx.1.1 ?_
  rw [projectFluc_apply,pt_snd,hx.1.2]
  refine eq_of_coords fun k => ?_
  rw [Q_apply]; split
  next he => subst k; exact hx.2.symm
  next => rfl

def projectedPath (p : Data) (e : ℝ) (n : ℕ) : StepPath p e →L[ℝ] StepPath p e :=
  (projectFluc n).compLeftContinuous ℝ (stepInterval p e)

theorem projectedPath_apply (p : Data) (e : ℝ) (n : ℕ) (v : StepPath p e)
    (t : stepInterval p e) : projectedPath p e n v t = projectFluc n (v t) := rfl

def bandMap (hs : past p e ≤ last p e) (n : ℕ) (τ : ℝ) (j : ℕ) (Z : Path) (x : ℝ)
    (v : StepPath p e) : StepPath p e :=
  mixMap hs n τ j Z x (projectedPath p e n v)

theorem CutDomain.mixMap_projection (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hτ : τ ∈ stepInterval p e) (hj : 0 < j) (hn : keeps n j)
    (hz : ContinuousOn Z (stepInterval p e)) (a : ℝ) (v : StepPath p e) :
    let w := mixMap (hτ.1.trans hτ.2) n τ j Z a v
    projectedPath p e n w = w := by
  intro w
  have hc := h.stepForcing_continuous he (hτ.1.trans hτ.2) n τ j hz v
  refine ContinuousMap.ext fun t => fluc.project ?_
  rw [show w t = _ from mixMap_eval _ a hc t]
  exact mixedInverse_fluc hτ hj hn hc (fun _ hh => stepForcing_fluc _ _ _ _ _ _ hh) t.property

theorem CutDomain.bandMap_iff (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hτ : τ ∈ stepInterval p e) (hj : 0 < j) (hn : keeps n j)
    (hz : ContinuousOn Z (stepInterval p e)) (a : ℝ) (v : StepPath p e) :
    bandMap (hτ.1.trans hτ.2) n τ j Z a v = v ↔
      mixMap (hτ.1.trans hτ.2) n τ j Z a v = v := by
  have hp := h.mixMap_projection he hτ hj hn hz a
  unfold bandMap
  constructor
  · intro h₁
    have h₂ := hp (projectedPath p e n v)
    dsimp only at h₂
    rw [h₁] at h₂
    rwa [h₂] at h₁
  · intro h₁
    have h₂ := hp v
    dsimp only at h₂
    rw [h₁] at h₂
    rw [h₂,h₁]

end FoldManifolds
