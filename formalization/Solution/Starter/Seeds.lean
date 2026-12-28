module
public import Solution.LinearFlow.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Retaining the active label coordinates at the starting section
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

def activeLow (p : Data) (n : ℕ) (e : ℝ) : W →L[ℝ] W := clipCL (J p e) ∘L clipCL n

theorem activeLow_apply (p : Data) (n : ℕ) (e : ℝ) (w : W) :
    activeLow p n e w = low p e (clip n w) := rfl

theorem activeLow_norm (p : Data) (n : ℕ) (e : ℝ) (w : W) : ‖activeLow p n e w‖ ≤ ‖w‖ :=
  (norm_clip_le _ _).trans (norm_clip_le _ _)

theorem activeLow_mem (n : ℕ) (e : ℝ) (hw : ‖w‖ < 2*p.r) :
    activeLow p n e w ∈ ballN n (2*p.r) ∧ low p e (activeLow p n e w) = activeLow p n e w := by
  refine ⟨⟨?_,(activeLow_norm _ _ _ _).trans_lt hw⟩,clip_idem _ _⟩
  rw [activeLow_apply,low,clip_comm,clip_idem]

theorem activeLow_eq (hw : w ∈ ballN n (2*p.r)) (ha : low p e w = w) :
    activeLow p n e w = w := by rw [activeLow_apply,hw.1,ha]

def activeSeed (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (k : Critical) :=
  seed p e A k ∘ activeLow p n e

theorem activeSeed_smooth (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (e : ℝ) (A : ℝ → ℝ) :
    ContDiffAt ℝ 1 (activeSeed p n e A k) w := by
  have hd := (baseField_smooth hg (activeLow_mem n e hw).1).comp w
    (activeLow p n e).contDiff.contDiffAt
  have hs : ContDiffAt ℝ 1 (ext ∘ activeLow p n e) w := extLI.contDiff.contDiffAt.comp w (activeLow p n e).contDiff.contDiffAt
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff.contDiffAt.comp w
    ((hd.add contDiffAt_const).prodMk hs)

theorem RootDomain.activeSeed_lip (h : RootDomain p δ) (hg : EntranceData p n k)
    (hw : ‖w‖ < 2*p.r) (hv : ‖v‖ < 2*p.r) (hs : s ∈ Icc (-p.h) p.h)
    (e : ℝ) (A : ℝ → ℝ) :
    ‖obs p s (activeSeed p n e A k w-activeSeed p n e A k v)‖ ≤
      (rootLip p+1) * ‖lower p s (ext (w-v))‖ := by
  refine (h.seed_lip hg (activeLow_mem n e hw).1 (activeLow_mem n e hv).1 hs e A).trans ?_
  rw [← map_sub]
  exact mul_le_mul_of_nonneg_left ((lower_ext_clip hs.2 _ _).trans (lower_ext_clip hs.2 _ _))
    (by linarith [h.lip])

theorem RootDomain.seed_size (h : RootDomain p δ) (hg : EntranceData p n k)
    (hw : w ∈ ballN n (2*p.r)) (ha : |A (past p e)| ≤ p.d) :
    ‖seed p e A k w‖ ≤ δ/2 + p.d := by
  have h₀ := zero_mem_ballN n (show 0 < 2*p.r by linarith [h.radius])
  have hi := h.seed_lip hg hw h₀ (s := p.h) ⟨by linarith [h.order],le_rfl⟩ e A
  rw [sub_zero,obs_self,lower_self,norm_ext] at hi
  refine (norm_le_norm_sub_add _ (seed p e A k 0)).trans
    (add_le_add (hi.trans (h.small_label hw).le) ?_)
  rw [seed,atBase_zero,hg.base,ext_zero,pt_fast_norm,
    show flat (A (past p e) - ub p) = flat (A (past p e))-flat (ub p) from
      flatLI.map_sub _ _,add_sub_cancel,norm_flat]
  exact ha

def started (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (w : W) := f.start (activeLow p n e w)

theorem Starter.lift (hf : Starter p n e A k f) (hw : ‖w‖ < 2*p.r) :
    Extended p n e (past p e) (last p e) (started p n e f w) ∧
    started p n e f w (past p e) = activeSeed p n e A k w :=
  hf _ (activeLow_mem n e hw).1 (activeLow_mem n e hw).2

theorem Starter.initial (hf : Starter p n e A k f) (hg : EntranceData p n k)
    (hw : ‖w‖ < 2*p.r) :
    HasFDerivAt (fun v => started p n e f v (past p e))
      (fderiv ℝ (activeSeed p n e A k) w) w := by
  refine ((activeSeed_smooth hg hw e A).differentiableAt
    one_ne_zero).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with v hv
  exact (hf.lift hv).2


end FoldManifolds
