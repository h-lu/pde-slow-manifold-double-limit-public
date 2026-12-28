module
public import Solution.Entry.Estimate
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An inverse on the physical image of a small perturbation of the identity
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {r L : ℝ} {d g : W → W} {z w : W}

def changed (d : W → W) (x : W) := x + d x
def inverseSet (r : ℝ) (d : W → W) := changed d '' ball 0 r

structure LabelInverse (r : ℝ) (d g : W → W) : Prop where
  inside : ball 0 (r/2) ⊆ inverseSet r d
  open_image : IsOpen (inverseSet r d)
  output : ∀ z ∈ inverseSet r d, ‖g z‖ < r
  right : ∀ z ∈ inverseSet r d, changed d (g z) = z
  left : ∀ w, ‖w‖ < r → g (changed d w) = w
  smooth : ∀ z ∈ inverseSet r d, ContDiffAt ℝ 1 g z
  lip : ∀ z ∈ inverseSet r d, ∀ y ∈ inverseSet r d, ‖g z-g y‖ ≤ 4/3*‖z-y‖

theorem changed_invertible (hd : ContDiffAt ℝ 1 d w) (hh : ‖fderiv ℝ d w‖ ≤ 1/4) :
    ∃ A : W ≃L[ℝ] W, HasFDerivAt (changed d) A.toContinuousLinearMap w := by
  have ht : ‖-fderiv ℝ d w‖ < 1 := by rw [norm_neg]; linarith
  refine ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub (-fderiv ℝ d w) ht),?_⟩
  change HasFDerivAt (changed d) (1 - -fderiv ℝ d w) w
  rw [sub_neg_eq_add]
  exact (hasFDerivAt_id _).add (hd.differentiableAt one_ne_zero).hasFDerivAt

theorem exists_label_inverse (hr : 0 < r) (hz : d 0 = 0)
    (hd : ∀ w, ‖w‖ < r → ContDiffAt ℝ 1 d w)
    (hh : ∀ w, ‖w‖ < r → ‖fderiv ℝ d w‖ ≤ 1/4) :
    ∃ g, LabelInverse r d g := by
  let _ : Nontrivial W := ⟨0,flat 1,fun h => by
    have h₀ : (0:ℝ) = 1 := by simpa using congrArg (fun x : W => x 0) h
    exact zero_ne_one h₀⟩
  let B := ball (0:W) r
  let A := ContinuousLinearEquiv.refl ℝ W
  have hl (x : W) (hx : x ∈ B) (y : W) (hy : y ∈ B) :
      ‖d x - d y‖ ≤ 1/4*‖x-y‖ :=
    (convex_ball (0:W) r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hd w (mem_ball_zero_iff.mp hw)).differentiableAt one_ne_zero)
      (fun w hw => hh w (mem_ball_zero_iff.mp hw)) hy hx
  have ha : ApproximatesLinearOn (changed d) A.toContinuousLinearMap B (1/4) := by
    intro x hx y hy
    change ‖(x+d x) - (y+d y) - (x-y)‖ ≤ _
    rw [add_sub_add_comm,add_sub_cancel_left]
    simpa using hl x hx y hy
  have he : ‖A.symm.toContinuousLinearMap‖₊ = 1 := ContinuousLinearMap.nnNorm_id
  have hc : Subsingleton W ∨ (1/4:NNReal) < ‖A.symm.toContinuousLinearMap‖₊⁻¹ :=
    Or.inr (by rw [he]; norm_num)
  let T := ha.toOpenPartialHomeomorph _ _ hc isOpen_ball
  have hm (z : W) (hz : z ∈ inverseSet r d) : T.symm z ∈ B := T.map_target hz
  have hi (z : W) (hz : z ∈ inverseSet r d) : changed d (T.symm z) = z := T.right_inv hz
  refine ⟨T.symm,?_,T.open_target,fun z hz => mem_ball_zero_iff.mp (hm z hz),hi,
    fun _ hw => T.left_inv (mem_ball_zero_iff.mpr hw),?_,?_⟩
  · have ht := ha.closedBall_subset_target hc isOpen_ball (b := 0) (ε := 3*r/4)
      (by positivity) (closedBall_subset_ball (by linarith))
    rw [he,show changed d 0 = 0 by simp [changed,hz]] at ht
    refine Subset.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)) ht
    push_cast; norm_num; linarith
  · intro z h
    have hw := mem_ball_zero_iff.mp (hm z h)
    obtain ⟨D,hD⟩ := changed_invertible (hd _ hw) (hh _ hw)
    exact T.contDiffAt_symm (f₀' := D) h hD (contDiffAt_id.add (hd _ hw))
  · intro z hz y hy
    have hn := norm_le_norm_sub_add (T.symm z - T.symm y) (-(d (T.symm z)-d (T.symm y)))
    rw [norm_neg,sub_neg_eq_add,← add_sub_add_comm,← changed,← changed,hi z hz,hi y hy] at hn
    linarith [hl _ (hm z hz) _ (hm y hy)]



namespace LabelInverse
variable (h : LabelInverse r d g)
include h

theorem derivative_bound (hz : z ∈ inverseSet r d) : ‖fderiv ℝ g z‖ ≤ 4/3 := by
  have hh : LipschitzOnWith (4/3) g (inverseSet r d) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_ofNat] using h.lip u hu v hv
  simpa using norm_fderiv_le_of_lipschitzOn ℝ (h.open_image.mem_nhds hz) hh

theorem near (hz : z ∈ inverseSet r d) : g z - z = -d (g z) := by
  have hi := h.right z hz
  unfold changed at hi
  calc
    _ = g z - (g z + d (g z)) := congrArg (fun y => g z - y) hi.symm
    _ = _ := by abel

theorem derivative_error (hz : z ∈ inverseSet r d)
    (hd : ContDiffAt ℝ 1 d (g z)) (hl : ‖fderiv ℝ d (g z)‖ ≤ L) :
    ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ W‖ ≤ L*(4/3) := by
  have hg := ((h.smooth _ hz).differentiableAt one_ne_zero).hasFDerivAt
  have he := hg.sub (hasFDerivAt_id z)
  have hv := ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp z hg).neg
  have heq := he.unique (hv.congr_of_eventuallyEq (by
    filter_upwards [h.open_image.mem_nhds hz] with y hy
    exact h.near hy))
  rw [heq,norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hl (h.derivative_bound hz) (norm_nonneg _) ((norm_nonneg _).trans hl))

end LabelInverse


end FoldManifolds
