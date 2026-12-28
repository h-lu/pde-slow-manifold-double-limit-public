module
public import Solution.Mixed.Unshift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact correspondence between path fixed points and admissible increments
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {j n l : ℕ} {e τ x t K b C : ℝ} {Y Z : Path}
  {y : StepPath p e} {hs : past p e ≤ last p e}

def WeightedPath (p : Data) (e τ : ℝ) (j : ℕ) (Y : Path) (y : StepPath p e) :=
  ∀ t : stepInterval p e, y t = tilting p e τ j Y t.val

theorem WeightedPath.eq {Y' : Path} (h : WeightedPath p e τ j Y y)
    (h' : WeightedPath p e τ j Y' y) : EqOn Y Y' (stepInterval p e) := by
  intro t ht
  have hu := (h ⟨t,ht⟩).symm.trans (h' ⟨t,ht⟩)
  apply smul_right_injective E (tilt_pos p e τ j t).ne'
  exact hu

def evalForce (p : Data) (n : ℕ) (e : ℝ) (Z : Path) : Path := fun t => cutForce p n e t (Z t)

theorem WeightedPath.forcing (h : WeightedPath p e τ j Y y) (hs : past p e ≤ last p e)
    (n : ℕ) (Z : Path) :
    EqOn (stepForcing hs n τ j Z y) (tilting p e τ j
      (evalForce p n e (Z+Y)-evalForce p n e Z)) (stepInterval p e) := by
  intro t ht
  rw [stepForcing_eval _ _ _ _ _ _ ht,h ⟨t,ht⟩]
  simp only [incForce,tilting,inv_smul_smul₀ (tilt_pos p e τ j t).ne',evalForce,
    Pi.sub_apply,Pi.add_apply]

theorem stepForcing_fluc (hs : past p e ≤ last p e) (n : ℕ) (τ : ℝ) (j : ℕ) (Z : Path)
    (y : StepPath p e) (ht : t ∈ stepInterval p e) : fluc n (stepForcing hs n τ j Z y t) := by
  rw [stepForcing_eval _ _ _ _ _ _ ht,incForce]
  exact ((cutForce_fluc _ _ _ _ _).sub (cutForce_fluc _ _ _ _ _)).smul _

theorem Mixed.to_fixed (h : Mixed p n e τ j x Z Y) (hτ : τ ∈ stepInterval p e)
    (hy : WeightedPath p e τ j Y y) (hc : Continuous (stepForcing hs n τ j Z y)) :
    mixMap hs n τ j Z x y = y := by
  have hd := h.data
  obtain ⟨_,_,F₁,F₂,h₁,h₂,hY,hr⟩ := h
  have he : EqOn (stepForcing hs n τ j Z y) (tilting p e τ j (F₂-F₁)) (stepInterval p e) := by
    intro t ht
    rw [hy.forcing hs n Z ht]
    simp only [tilting,evalForce,Pi.sub_apply,Pi.add_apply,(hr _ ht).2.1.eq,(hr _ ht).2.2.eq]
  have hu := (mixedInverse_iff (x := x) hτ hc).mpr
    ⟨mixedData_tilt.mpr hd,(shiftHeat_iff hY.2.1 hY.2.2.1 he).mpr hY.2.2.2.2⟩
  exact ContinuousMap.ext fun t => (mixMap_eval hs x hc t).trans
    ((hu t.property).symm.trans (hy t).symm)

variable (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
include h he

theorem CutDomain.eval_continuous (hz : ContinuousOn Z (stepInterval p e)) (n : ℕ) :
    ContinuousOn (evalForce p n e Z) (stepInterval p e) :=
  (h.force_continuous he n).comp (f := fun t => (t,Z t)) (continuousOn_id.prodMk hz)
    fun _ ht => ⟨ht,trivial⟩

theorem CutDomain.mixed_of_fixed (hτ : τ ∈ stepInterval p e) (hj : 0 < j) (hn : keeps n j)
    (hz : ContinuousOn Z (stepInterval p e)) (hy : mixMap hs n τ j Z x y = y) :
    ∃ Y, WeightedPath p e τ j Y y ∧ Mixed p n e τ j x Z Y := by
  let F := stepForcing hs n τ j Z y
  let V := mixedInverse p e τ j x F
  let Y := untilting p e τ j V
  have hc : Continuous F := h.stepForcing_continuous he hs n τ j hz y
  have hv : Continuous V := linearMixed_continuous _ _ _ _ _ _ _ hc
  have hY : ContinuousOn Y (stepInterval p e) := (untilting_continuous _ _ _ _ hv).continuousOn
  have hw : WeightedPath p e τ j Y y := by
    intro t
    rw [show tilting p e τ j Y = V from tilting_untilting _ _ _ _ _]
    exact (congrArg (fun v : StepPath p e => v t) hy).symm.trans (mixMap_eval hs x hc t)
  have hfl (t : ℝ) (ht : t ∈ stepInterval p e) : fluc n (Y t) :=
    (mixedInverse_fluc (x := x) hτ hj hn hc (fun _ hh => stepForcing_fluc _ _ _ _ _ _ hh) ht).smul _
  have hv' : EqOn (tilting p e τ j Y) V (stepInterval p e) := by
    rw [show tilting p e τ j Y = V from tilting_untilting _ _ _ _ _]
    exact fun _ _ => rfl
  obtain ⟨hd,hf⟩ := (mixedInverse_iff hτ hc).mp hv'
  have h₁ := h.eval_continuous he hz n
  have h₂ := h.eval_continuous he (hz.add hY) n
  have hH := (shiftHeat_iff hY (h₂.sub h₁) (hw.forcing hs n Z)).mp hf
  exact ⟨Y,hw,mixed_of_data (mixedData_tilt.mp hd) h₁ h₂
    ⟨hs,hY,h₂.sub h₁,fun t ht => (hfl t ht).1,hH⟩ fun t ht =>
      ⟨hfl t ht,cutForce_rhs (h.regular he ht _) _,cutForce_rhs (h.regular he ht _) _⟩⟩


end FoldManifolds
