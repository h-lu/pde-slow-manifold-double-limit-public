module
public import Solution.Paths.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C¹ dependence of any selected increment in the supremum norm
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H D τ t a : ℝ}
  {Z Y F G : Path} {v w : StepPath p e}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {x : V}
  {T X₀ : V → ℝ} {B W₀ : V → Path}

theorem pathOf_weighted (hy : ContinuousOn Y (stepInterval p e)) (τ : ℝ) (j : ℕ) :
    WeightedPath p e τ j Y (conjugate p e (slowRate p e j) τ (pathOf p e Y)) := by
  intro t
  rw [conjugate_apply,pathOf_apply hy]; rfl

variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g : StepGate p e j (forceLip p l b C) (remoteBase p l b C e) H D)
  (ht : ContDiffAt ℝ 1 T x) (hx : ContDiffAt ℝ 1 X₀ x)
  (hb : ContDiffAt ℝ 1 (fun z => pathOf p e (B z)) x)
  (hz : ∀ᶠ z in 𝓝 x, ContinuousOn (B z) (stepInterval p e))
  (hu : ∀ᶠ z in 𝓝 x, T z ∈ stepInterval p e)
  (hm : ∀ᶠ z in 𝓝 x, Mixed p n e (T z) j (X₀ z) (B z) (W₀ z))
include h he g ht hx hb hz hu hm

theorem ForceJets.increment_smooth :
    ContDiffAt ℝ 1 (fun z => pathOf p e (W₀ z)) x := by
  let L := fun z => conjugate p e (slowRate p e j) (T z) (pathOf p e (W₀ z))
  let A := fun z => mixMap g.span n (T z) j (B z) (X₀ z)
  have hf : ContDiffAt ℝ 1 (Function.uncurry A) (x,L x) :=
    h.mixMap_smooth he g ht hx hb hz n (L x)
  have hv : ∀ᶠ z in 𝓝 x, A z (L z) = L z := by
    filter_upwards [hu,hm,hz] with z h₁ h₂ h₃
    exact h₂.to_fixed h₁ (pathOf_weighted h₂.continuous _ _)
      (h.stepForcing_continuous he g.span n _ _ h₃ _)
  obtain ⟨m,hc⟩ := h.uniform_iterate he g
  have hh : ContDiffAt ℝ 1 L x := iterate_contDiffAt hf hv m (by
    filter_upwards [hu,hz] with z h₁ h₂ using hc _ h₁ _ h₂ n _)
  apply (conjugate_smooth ht hh (-slowRate p e j)).congr_of_eventuallyEq
  filter_upwards with z
  refine ContinuousMap.ext fun t => ?_
  unfold L
  rw [conjugate_inverse,conjugate_apply]
  exact (inv_smul_smul₀ (tilt_pos p e (T z) j t.val).ne' _).symm

end FoldManifolds

