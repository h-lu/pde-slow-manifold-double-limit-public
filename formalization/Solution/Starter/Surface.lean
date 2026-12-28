module
public import Solution.Starter.Compatibility
public import Solution.Starter.Dependence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operator norm continuity of the finite set of active starting columns
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {l u t : ℝ} {Z V : W → Path} {S : Set W} {w : W} {x : D}

def labelDiff (Z : W → Path) (t : ℝ) (w : W) := fderiv ℝ (fun v => Z v t) w

structure TimeSurface (l u : ℝ) (S : Set W) (Z V : W → Path) : Prop where
  interval : l < u
  labels : IsOpen S
  curve : ∀ w ∈ S, TimeCurve l u (Z w) (V w)
  label : ∀ t ∈ Icc l u, ∀ w ∈ S, DifferentiableAt ℝ (fun v => Z v t) w
  velocity : ContinuousOn (fun z : ℝ × W => V z.2 z.1) (Icc l u ×ˢ S)
  operators : ContinuousOn (Function.uncurry (labelDiff Z)) (Icc l u ×ˢ S)

theorem active_columns {A : ℝ × W → W →L[ℝ] E} {T : Set (ℝ × W)} {n : ℕ} (hn : 0 < n)
    (h : ∀ z ∈ T, ∀ w, A z (clip n w) = A z w)
    (hc : ∀ w, ContinuousOn (fun z => A z w) T) : ContinuousOn A T := by
  let f := fun j => coeffCL j ∘L extLI.toContinuousLinearMap
  have hi (j : ℕ) : ContinuousOn (fun z => (f j).smulRight (A z (tail (axis j)))) T :=
    (ContinuousLinearMap.smulRightL ℝ W E (f j)).continuous.comp_continuousOn (hc _)
  refine (continuousOn_finsetSum (Finset.range n) (fun j _ => hi j)).congr ?_
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  rw [← h z hz v,clip,P_sum hn,sum_apply]
  change A z (tailCL _) = _
  rw [map_sum,map_sum]
  simp only [map_smul,ContinuousLinearMap.smulRight_apply]
  rfl

theorem labelDiff_clip {n : ℕ} (hz : ∀ v, Z (clip n v) = Z v)
    (hd : DifferentiableAt ℝ (fun v => Z v t) w) (v : W) :
    labelDiff Z t w (clip n v) = labelDiff Z t w v := by
  let T := ⇑(clipCL n) + (fun _ => w-clip n w)
  have ht : ∀ a, Z (T a) = Z a := by
    intro a
    rw [← hz (T a)]
    simp only [T,Pi.add_apply,clipCL_apply,clip_add,clip_idem,clip_orth,add_zero,hz]
  have he : T w = w := by simp [T]
  have hd' : HasFDerivAt (fun v => Z v t) (labelDiff Z t w) (T w) := by
    rw [he]; exact hd.hasFDerivAt
  have hh := hd'.comp w (show HasFDerivAt T (clipCL n) w from
    (clipCL n).hasFDerivAt.add_const _)
  have hf : ((fun v => Z v t) ∘ T) = fun v => Z v t := funext fun a => congrFun (ht a) t
  rw [hf] at hh
  exact DFunLike.congr_fun hh.fderiv.symm v


end FoldManifolds
