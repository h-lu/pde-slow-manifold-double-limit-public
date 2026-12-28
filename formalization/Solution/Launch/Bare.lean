module
public import Solution.Launch.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The translated elliptic graph and the flow with every initial mode free
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

def plainSeed (p : Data) (n : ℕ) (a : ℝ) (k : Critical) (w : W) :=
  pt (baseLift p n k w + flat (a-ub p)) (ext (clip n w))

def bare (p : Data) (n : ℕ) (e τ a : ℝ) (k : Critical) (w : W) : Path :=
  Classical.epsilon (fun Y => Y τ = plainSeed p n a k w ∧ Extended p n e τ (last p e) Y)

theorem bare_clip (p : Data) (n : ℕ) (e τ a : ℝ) (k : Critical) (w : W) :
    bare p n e τ a k (clip n w) = bare p n e τ a k w := by
  simp only [bare,plainSeed,baseLift,Function.comp_apply,clip_idem]

theorem plainSeed_zero (hg : EntranceData p n k) (a : ℝ) :
    plainSeed p n a k 0 = pt (flat a) 0 := by
  simp only [plainSeed,baseLift,baseField,Function.comp_apply,clip_zero,ext_zero,atBase_zero,
    hg.base,show flat (a-ub p) = flat a - flat (ub p) from flatLI.map_sub _ _,add_sub_cancel]

theorem plainSeed_smooth (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (a : ℝ) :
    ContDiffAt ℝ 1 (plainSeed p n a k) w :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff.contDiffAt.comp w
    (((baseLift_smooth hg hw).add contDiffAt_const).prodMk
      (extLI.contDiff.contDiffAt.comp w (clipCL n).contDiff.contDiffAt))

theorem Starter.bare (hf : Starter p n e A k f)
    (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hw : w ∈ ballN n (2*p.r)) (ha : low p e w = w) :
    EqOn (f.start w) (FoldManifolds.bare p n e (past p e) (A (past p e)) k w)
      (stepInterval p e) := by
  obtain ⟨hy,hi⟩ := hf _ hw ha
  have hr : ∃ Y : Path, Y (past p e) = plainSeed p n (A (past p e)) k w ∧
      Extended p n e (past p e) (last p e) Y :=
    ⟨_,by rw [hi,plainSeed,baseLift_apply hw,hw.1]; rfl,hy⟩
  have hd := Classical.epsilon_spec hr
  refine Extended.unique h.order h.length h.cutoff h.scale he.1.le hy hd.2 ?_
  rw [hi,FoldManifolds.bare,hd.1,plainSeed,baseLift_apply hw,hw.1]; rfl

namespace LaunchTime
variable (d : LaunchTime p e τ) (h : ForceJets p l K b C M) (hg : EntranceData p n k)
include d h hg

theorem solution (a : ℝ) (hw : ‖w‖ < 2*p.r) :
    bare p n e τ a k w τ = plainSeed p n a k w ∧
      Extended p n e τ (last p e) (bare p n e τ a k w) := by
  obtain ⟨Y,_,hi,hy,_⟩ := h.solve d.small d.length.le d.range
    (hg.seed (clip_mem_ballN n hw) e (fun _ => a))
  exact Classical.epsilon_spec (p := fun Y : Path => Y τ = plainSeed p n a k w ∧
    Extended p n e τ (last p e) Y) ⟨Y,hi,hy⟩

theorem nearby (a : ℝ) (hw : ‖w‖ < 2*p.r) :
    ∀ᶠ v in 𝓝 w, Extended p n e τ (last p e) (bare p n e τ a k v) := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with v hv
  exact (d.solution h hg a hv).2

theorem initial (a : ℝ) (hw : ‖w‖ < 2*p.r) :
    HasFDerivAt (fun v => bare p n e τ a k v τ) (fderiv ℝ (plainSeed p n a k) w) w := by
  refine ((plainSeed_smooth hg hw a).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with v hv
  exact (d.solution h hg a hv).1

theorem columns (a : ℝ) (hw : ‖w‖ < 2*p.r) (v : W) :
    Pulse p n e τ (bare p n e τ a k w) 0 (fun t => labelDiff (bare p n e τ a k) t w v) :=
  d.derivative_path h (d.nearby h hg a hw) (d.initial h hg a hw) v

theorem labels (a : ℝ) (hw : ‖w‖ < 2*p.r) (ht : t ∈ launchSpan p e τ) :
    DifferentiableAt ℝ (fun v => bare p n e τ a k v t) w :=
  (d.differentiable h (d.nearby h hg a hw) (d.initial h hg a hw) ht).1

end LaunchTime

end FoldManifolds
