module
public import Solution.Fold.Continuity
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularity off the fold in the full slow-field space
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def speedCL : X × ℝ →L[ℝ] SpeedArg :=
  let u := ContinuousLinearMap.fst ℝ X ℝ
  let a := ContinuousLinearMap.snd ℝ X ℝ
  (pairCL.comp (a.prod (tailCL.comp u))).prod ((coeffCL 0).comp u)

@[simp] theorem speedCL_apply (q : X × ℝ) : speedCL q = (par q.2 (tail q.1),q.1 0) := rfl

variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {a b s t x x' : ℝ} {z z' : W} {n : ℕ} {v : X}

theorem velocity_left (hv : v ∈ h.strip n) : d.velocity n (speedCL (v,h.left n v)) = 0 := by
  have hu := h.inside ((h.left_inside hv).trans_le h.withinA) (hv.2.1.trans_le h.room.2)
  have he := (h.root n).root _ hu
  rw [h.left_root hv] at he
  exact he

theorem smooth_left (hv : v ∈ h.strip n) (hp : 0 < h.gap n v) :
    ContDiffAt ℝ 3 (h.left n) v := by
  let f := d.velocity n ∘ speedCL
  let x := (v,h.left n v)
  have ha := (h.left_inside hv).trans_le h.withinA
  have hx : speedCL x ∈ speedDomain d.A d.V d.Z := ⟨ha.le,hv.2.1.trans_le h.zslow,hv.1.le⟩
  obtain ⟨_,_,hj⟩ := d.velocity_jets
  have hf : ContDiffAt ℝ 3 f x := ((hj n).smooth _ hx).comp x speedCL.contDiff.contDiffAt
  have hd := ((hj n).hasFDerivAt hx).comp x speedCL.hasFDerivAt
  have he : verticalD f x = deriv (fun a => d.speed n (par a v)) (h.left n v) := by
    rw [verticalD,show fderiv ℝ f x = _ from hd.fderiv,
      (d.speed_derivative n ha hv.1.le (hv.2.1.trans_le h.zslow)).deriv,
      ContinuousLinearMap.comp_apply,speedCL_apply]
    simp [x]
  have hn : verticalD f x < 0 :=
    he.trans_lt ((h.attracts hv).trans_lt
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h.attraction_pos) (Real.sqrt_pos.mpr hp)))
  have hi : (fderiv ℝ f x ∘L ContinuousLinearMap.inr ℝ X ℝ).IsInvertible :=
    real_map_invertible _ hn.ne
  have h₃ : (3:ℕ∞ω) ≠ 0 := by norm_num
  have ht : ContinuousAt (fun v => (v,h.left n v)) v :=
    continuousAt_id.prodMk ((h.continuous_left n).continuousAt (h.positive_nhds hv hp))
  refine (hf.contDiffAt_implicitFunction h₃ hi).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually (hf.eventually_apply_eq_iff_implicitFunction h₃ hi),
    h.positive_nhds hv hp] with y hy hs
  exact (hy.mp ((h.velocity_left hs).trans (h.velocity_left hv).symm)).symm

theorem smooth_field (hv : v ∈ h.strip n) (hp : 0 < h.gap n v) :
    ContDiffAt ℝ 3 (h.field n) v := by
  have hl := h.smooth_left hv hp
  have hi := (pairCL.contDiff (𝕜 := ℝ) (n := 3)).contDiffAt.comp v (hl.prodMk contDiffAt_id)
  have hg := (d.graph_smooth n (h.patch hv (h.left n v))).1
  exact (flatLI.contDiff.contDiffAt.comp v hl).add (hg.comp v (f := fun x => par (h.left n x) x) hi)

end BranchPlan

end FoldManifolds
