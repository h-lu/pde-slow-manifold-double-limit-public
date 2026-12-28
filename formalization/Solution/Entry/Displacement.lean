module
public import Solution.Entry.Derivative
public import Solution.Entry.Short
public import Solution.Recovery.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The change in physical entrance coordinates as a map on the full label space
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}

def entryError (p : Data) (n : ℕ) (k : Critical) (f : Frame) (w : W) : E :=
  lift n f.ψ (par 0 w) - (ptFast (baseLift p n k w) + slowAxis w + ptSlow (flat p.b))

theorem entryError_fast (p : Data) (n : ℕ) (k : Critical) (f : Frame) :
    (uEntry f - baseField p k) ∘ clip n = fastCL ∘ entryError p n k f := by
  funext w
  change uEntry f (clip n w) - baseLift p n k w =
    uEntry f (clip n w) + 0 - (baseLift p n k w + 0 + 0)
  simp

theorem entryError_slow (p : Data) (n : ℕ) (k : Critical) (f : Frame) :
    (zEntry f - id) ∘ clip n = (tailCL ∘L slowCL) ∘ entryError p n k f := by
  funext w
  change tail (f.ψ (par 0 (clip n w))).snd-clip n w =
    tailCL (((f.ψ (par 0 (clip n w))).snd + ext (w-clip n w))-
      (0 + ext w + flat p.b))
  rw [zero_add,map_sub,map_add,map_add]
  simp only [tailCL_apply,tail_ext,tail_flat,add_zero]
  abel

theorem JetPlan.entrance_mem (q : JetPlan p l n K b C M e H N E₀ S)
    (hw : ‖w‖ < 2*p.r) : par 0 w ∈ jetDomain p e := by
  have := q.force.entry
  have := q.chain.parameter.1
  exact jetDomain_mem q.force.order q.force.entry q.chain.parameter.1
    ⟨⟨le_rfl,show 0 ≤ horizon p e by unfold horizon; positivity⟩,hw⟩

theorem JetPlan.entry_error (q : JetPlan p l n K b C M e H N E₀ S)
    (hw : ‖w‖ < 2*p.r) :
    entryError p n (S.crit n) (S.m e n) w =
    started p n e (S.m e n) w 0 - slowAxis (activeLow p n e w) -
      ptFast (baseLift p n (S.crit n) w) +
      remainder p n e (S.m e n) (J p e) (par 0 w) := by
  rw [entryError,q.wide.lift_start (q.entrance_mem hw).1,par_snd,par_fst,map_sub,
    show meanPath p e 0 = ptSlow (flat p.b) by simp [meanPath,FoldManifolds.clock]]
  change started p n e (S.m e n) w 0 + _ + _ + _ - _ = _
  abel

theorem RecoveryPlan.entry_smooth (q : RecoveryPlan p l n K b C M e H N E₀ δ S)
    (hw : ‖w‖ < 2*p.r) :
    ContDiffAt ℝ 1 (entryError p n (S.crit n) (S.m e n)) w :=
  ((q.smooth_lift (q.entrance_mem hw)).comp w parLabel.contDiff.contDiffAt).sub
    (((ptFast.contDiff.contDiffAt.comp w (baseLift_smooth q.entrance hw)).add
      slowAxis.contDiff.contDiffAt).add contDiffAt_const)

theorem baseLift_clip_deriv (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (v : W) :
    fderiv ℝ (baseLift p n k) (clip n w) (clip n v) = fderiv ℝ (baseLift p n k) w v := by
  have he : baseLift p n k ∘ clip n = baseLift p n k := by
    ext1 z; simp only [baseLift,Function.comp_apply,clip_idem]
  have hd := (((baseLift_smooth hg ((norm_clip_le n w).trans_lt hw)).differentiableAt
    one_ne_zero).hasFDerivAt.comp w (clipCL n).hasFDerivAt).fderiv
  rw [he] at hd
  exact (congrArg (fun A : W →L[ℝ] X => A v) hd).symm

theorem RootStability.active_error (h : RootStability p δ M) (hg : EntranceData p n k)
    (hw : ‖w‖ < p.r) (he : 0 < e) (he' : e ≤ p.r) (hj : (J p e:ℝ)⁻¹ ≤ e^2)
    (A : ℝ → ℝ) (v : W) :
    ‖fderiv ℝ (activeSeed p n e A k) w v - slowAxis (activeLow p n e v) -
      ptFast (fderiv ℝ (baseLift p n k) w v)‖ ≤
      (2*highConstant p+2*rootCurvature p M)*e*‖v‖ := by
  have hw' : ‖w‖ < 2*p.r := by linarith
  have hi := h.high_derivative hg ((norm_clip_le n w).trans_lt hw) he he' hj
  have hh := (ContinuousLinearMap.le_of_opNorm_le _ hi (clip n v)).trans
    (mul_le_mul_of_nonneg_left (norm_clip_le n v) ((norm_nonneg _).trans hi))
  rw [sub_apply,baseLift_clip_deriv hg hw' v,norm_sub_rev] at hh
  rw [activeSeed_deriv hg hw']
  change ‖pt _ (ext (activeLow p n e v)) - pt 0 (ext (activeLow p n e v)) - pt _ 0‖ ≤ _
  rw [pt_sub,sub_zero,sub_self,pt_sub,sub_zero,pt_fast_norm]
  exact hh


end FoldManifolds
