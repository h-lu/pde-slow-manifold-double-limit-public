module
public import Solution.Mixed.Nonlinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weighted mixed integral equation on continuous paths
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


abbrev StepPath (p : Data) (e : ℝ) := OnTime (past p e) (last p e)

variable {p : Data} {j n l : ℕ} {e τ t i K b C L R A H D : ℝ} {Z : Path}

def stepForcing (h : past p e ≤ last p e) (n : ℕ) (τ : ℝ) (j : ℕ)
    (Z : Path) (y : StepPath p e) : Path :=
  clippedForcing h (fun t => incForce p n e τ j t (Z t)) y

theorem stepForcing_eval (h : past p e ≤ last p e) (n : ℕ) (τ : ℝ) (j : ℕ)
    (Z : Path) (y : StepPath p e) (ht : t ∈ stepInterval p e) :
    stepForcing h n τ j Z y t = incForce p n e τ j t (Z t) (y ⟨t,ht⟩) := by
  simp only [stepForcing,clippedForcing,projIcc_of_mem h ht]

theorem tilt_continuous (p : Data) (e τ : ℝ) (j : ℕ) : Continuous (tilt p e τ j) := by
  unfold tilt; fun_prop

theorem CutDomain.stepForcing_continuous (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hs : past p e ≤ last p e) (n : ℕ) (τ : ℝ) (j : ℕ)
    (hz : ContinuousOn Z (stepInterval p e)) (y : StepPath p e) :
    Continuous (stepForcing hs n τ j Z y) := by
  let a : ℝ → ℝ := fun t => (projIcc _ _ hs t).val
  have ha : Continuous a := continuous_subtype_val.comp continuous_projIcc
  have ham (t : ℝ) : a t ∈ stepInterval p e := (projIcc _ _ hs t).property
  have hw : Continuous (Z ∘ a) := hz.comp_continuous ha ham
  have hc (f : ℝ → E) (hf : Continuous f) : Continuous (fun t => cutForce p n e (a t) (f t)) :=
    (h.force_continuous he n).comp_continuous (f := fun t => (a t, f t)) (ha.prodMk hf)
      (fun t => ⟨ham t,trivial⟩)
  have hv : Continuous (fun t => tilt p e τ j (a t)) := (tilt_continuous p e τ j).comp ha
  have hi := hv.inv₀ (fun t => (tilt_pos p e τ j (a t)).ne')
  have hy : Continuous (fun t => y (projIcc _ _ hs t)) := y.continuous.comp continuous_projIcc
  exact hv.smul ((hc _ (hw.add (hi.smul hy))).sub (hc _ hw))

def mixMap (hs : past p e ≤ last p e) (n : ℕ) (τ : ℝ) (j : ℕ) (Z : Path) (x : ℝ)
    (y : StepPath p e) : StepPath p e :=
  let F := stepForcing hs n τ j Z y
  if hc : Continuous F then
    ⟨fun t => mixedInverse p e τ j x F t.val,
      (linearMixed_continuous _ _ _ _ _ _ _ hc).comp continuous_subtype_val⟩
  else 0

theorem mixMap_eval (hs : past p e ≤ last p e) (x : ℝ) {y : StepPath p e}
    (hc : Continuous (stepForcing hs n τ j Z y)) (t : stepInterval p e) :
    mixMap hs n τ j Z x y t = mixedInverse p e τ j x (stepForcing hs n τ j Z y) t.val := by
  rw [mixMap,dite_eq_left hc]
  rfl

def PathBound (p : Data) (e : ℝ) (j : ℕ) (L D τ i A : ℝ) (y : StepPath p e) : Prop :=
  ∀ t : stepInterval p e, StepBall p e j L D τ t A (obs p i (y t))

theorem CutDomain.map_bound (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (g : StepGate p e j (forceLip p l b C) (remoteBase p l b C e) H D)
    (hτ : τ ∈ stepInterval p e) (hz : ContinuousOn Z (stepInterval p e))
    (hi : i ∈ Icc (-p.h) p.h) (hA : 0 ≤ A) {y w : StepPath p e}
    (hw : PathBound p e j (forceLip p l b C) D τ i A (y-w)) (n : ℕ) (x z : ℝ) :
    PathBound p e j (forceLip p l b C) D τ i
      (A/2 + |(q p j)^((i-p.h)/2)*(x-z)|)
      (mixMap g.span n τ j Z x y - mixMap g.span n τ j Z z w) := by
  have hc := h.stepForcing_continuous he g.span n τ j hz
  let Y := fun t => obs p i ((y-w) (projIcc _ _ g.span t))
  intro t
  rw [ContinuousMap.sub_apply,mixMap_eval _ _ (hc y),mixMap_eval _ _ (hc w),
    obs_mixed_sub hi.2 t.property (hc y) (hc w)]
  apply g.linear_bound (X₀ := Y) hA hτ ((obs_continuous hi.2).comp ((hc y).sub (hc w))) _ _ _ t.property
  · intro r hr
    simpa only [Y,projIcc_of_mem g.span hr] using hw ⟨r,hr⟩
  · intro r hr
    simp only [Y,projIcc_of_mem g.span hr,Function.comp_apply,Pi.sub_apply,
      ContinuousMap.sub_apply,stepForcing_eval _ _ _ _ _ _ hr]
    exact h.inc_source he g.parameter.2 g.row hr hi n τ _ _ _


end FoldManifolds
