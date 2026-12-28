module
public import Solution.Starter.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous first partial derivatives for every starting trajectory
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

theorem started_low (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (w : W) :
    started p n e f (low p e w) = started p n e f w := by
  simp only [started,activeLow_apply,low,clip_comm n (J p e),clip_idem]

theorem Starter.near (hf : Starter p n e A k f) (hw : ‖w‖ < 2*p.r) :
    ∀ᶠ v in 𝓝 w, Extended p n e (past p e) (last p e) (started p n e f v) := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with v hv
  exact (hf.lift hv).1

theorem Starter.surface (hf : Starter p n e A k f) (hg : EntranceData p n k)
    (hd : RootDomain p δ) (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1) :
    ∃ V, TimeSurface (past p e) (last p e) {w | ‖w‖ < 2*p.r} (started p n e f) V ∧
      ∀ w, ‖w‖ < 2*p.r → VarPath p n e (started p n e f w) 1 (V w) ∧
        V w (past p e) = seedSpeed p n e A k (activeLow p n e w) := by
  let S := {w : W | ‖w‖ < 2*p.r}
  let Y := started p n e f
  have hy (w : W) (hw : w ∈ S) := (hf.lift hw).1
  have hy₀ : ContinuousOn (fun w => Y w (past p e)) S :=
    fun _ hw => (hf.initial hg hw).continuousAt.continuousWithinAt
  choose! V hv hv₀ using fun w (hw : w ∈ S) =>
    h.variation he (hy _ hw).continuous n 1 (seedSpeed p n e A k (activeLow p n e w))
  have hc : ContinuousOn (fun w => V w (past p e)) S :=
    (show ContinuousOn (seedSpeed p n e A k ∘ activeLow p n e) S from
      fun _ hw => (hd.speed_continuous h he hg hw A).continuousWithinAt).congr
      (fun _ hw => hv₀ _ hw)
  have hl (t : ℝ) (ht : t ∈ stepInterval p e) (w : W) (hw : w ∈ S) :
      DifferentiableAt ℝ (fun v => Y v t) w :=
    (h.differentiable he he' (hf.near hw) (hf.initial hg hw) ht).1
  refine ⟨V,⟨h.interval he,isOpen_lt continuous_norm continuous_const,?_,hl,
    h.column_continuous he he' hy hv hy₀ hc,?_⟩,fun w hw => ⟨hv w hw,hv₀ w hw⟩⟩
  · intro w hw
    refine h.velocity he he' (hy _ hw) (hv _ hw) ?_
    rw [hv₀ _ hw,evalForce,(hf.lift hw).2]
    exact seed_compatible hg (activeLow_mem n e hw).1 (activeLow_mem n e hw).2 A
  refine active_columns (J_pos p e) (fun z hz => labelDiff_clip
    (started_low p n e f) (hl _ hz.1 _ hz.2)) (fun v => ?_)
  have hV (w : W) (hw : w ∈ S) :
      VarPath p n e (Y w) 0 (fun t => labelDiff Y t w v) :=
    h.derivative_path he he' (hf.near hw) (hf.initial hg hw) v
  refine h.column_continuous he he' hy hV hy₀ ?_
  have hc' : ContinuousOn (fderiv ℝ (activeSeed p n e A k)) S :=
    fun _ hw => ((activeSeed_smooth hg hw e A).continuousAt_fderiv one_ne_zero).continuousWithinAt
  refine (hc'.clm_apply (continuousOn_const (c := v))).congr ?_
  intro w hw
  exact DFunLike.congr_fun (hf.initial hg hw).fderiv v


end FoldManifolds

