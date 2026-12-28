module
public import Solution.Differentiation.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous differentiability of all finite prefixes into path space
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}

def StartSmooth (p : Data) (n : ℕ) (e : ℝ) (f : Frame) :=
  ∀ t ∈ stepInterval p e, ∀ w : W, ‖w‖ < 2*p.r →
    ContDiffAt ℝ 1 (starterMap p n e f) (par t w)

theorem StarterBounds.smooth (hs : StarterBounds p S n e E₀) :
    StartSmooth p n e (S.m e n) := by
  intro t ht w hw
  obtain ⟨hu,hv⟩ := activeLow_mem n e hw
  let B := activeCL (J p e) ∘L activeCL n
  have he (x : D) : B x = par x.fst (activeLow p n e x.snd) := by
    simp only [B,ContinuousLinearMap.comp_apply,active_apply,par_fst,par_snd]; rfl
  let F := starterMap p n e (S.m e n)
  have hc : ContDiffAt ℝ 1 F (B (par t w)) := by
    rw [he]; exact (hs _ hu hv _ ht).1
  have hi : F ∘ B = F := by
    ext1 x
    rw [Function.comp_apply,he]
    simp only [F,starterMap,par_fst,par_snd,activeLow_apply,low,
      clip_comm n (J p e),clip_idem]
  have hc' := hc.comp (par t w) B.contDiff.contDiffAt
  rw [hi] at hc'
  exact hc'

theorem atStart_diff (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (t : ℝ) (x : D)
    (hd : DifferentiableAt ℝ (starterMap p n e f) (par t x.snd)) :
    HasFDerivAt (fun z : D => started p n e f z.snd t)
      (fderiv ℝ (starterMap p n e f) (par t x.snd) ∘L parLabel ∘L labelCL) x := by
  let F := fun z : D => par t z.snd
  have he : F = fun z => par t 0 + (parLabel ∘L labelCL) z := by
    ext1 z
    change par t z.snd = par t 0 + par 0 z.snd
    rw [par_add,add_zero,zero_add]
  have hh : HasFDerivAt F (parLabel ∘L labelCL) x := by
    rw [he]; exact (parLabel ∘L labelCL).hasFDerivAt.const_add _
  exact hd.hasFDerivAt.comp x hh

theorem StartSmooth.paths (hs : StartSmooth p n e f) (hf : WideSteps p n e f)
    (hx : x ∈ wideSet p e) :
    ContDiffAt ℝ 1 (fun z : D => pathOf p e (started p n e f z.snd)) x := by
  let T := stepInterval p e
  let F := starterMap p n e f
  let L := fun (y : D) (r : T) => fderiv ℝ F (par r.val y.snd) ∘L parLabel ∘L labelCL
  have hc : ContinuousOn (Function.uncurry L) (wideSet p e ×ˢ univ) := by
    intro z hz
    have h₁ : Continuous (fun z : D × T => par z.2.val z.1.snd) := by
      have he : (fun z : D × T => par z.2.val z.1.snd) =
          fun z => parTime z.2.val + parLabel (labelCL z.1) := by
        ext1 z
        change par _ _ = par _ 0 + par 0 _
        rw [par_add,zero_add,add_zero]; rfl
      rw [he]; fun_prop
    have h₂ := (hs _ z.2.property _ hz.1.2).continuousAt_fderiv one_ne_zero
    exact ((h₂.comp (f := fun z : D × T => par z.2.val z.1.snd) h₁.continuousAt).clm_comp
      continuousAt_const).continuousWithinAt
  refine smooth_path_columns (wide_open p e) hx
    (ContinuousMap.continuousOn_mkD_of_uncurry L 0 hc) ?_
  intro y hy r
  have hc' : Continuous (L y) :=
    continuousOn_univ.mp
      (hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hy,mem_univ _⟩))
  rw [ContinuousMap.mkD_of_continuous hc']
  refine (atStart_diff p n e f r.val y
    ((hs _ r.property _ hy.2).differentiableAt one_ne_zero)).congr_of_eventuallyEq ?_
  filter_upwards [(wide_open p e).eventually_mem hy] with z hz
  exact pathOf_apply (hf.start _ hz.2).continuous r



theorem pathOf_add (hz : ContinuousOn Z (stepInterval p e))
    (hy : ContinuousOn Y (stepInterval p e)) :
    pathOf p e (Z+Y) = pathOf p e Z + pathOf p e Y := by
  ext1 t
  rw [ContinuousMap.add_apply,pathOf_apply hz,pathOf_apply hy,pathOf_apply (hz.add hy)]
  rfl

namespace WideSteps
variable (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
  (h : ForceJets p l K b C M) (g : ChainGate p l b C M e H N R) (hx : x ∈ wideSet p e)
include hf hs h g hx

theorem smooth (j : ℕ) : ContDiffAt ℝ 1 (fun z => pathOf p e (readPrefix p n e f j z)) x := by
  induction j with
  | zero => simp only [readPrefix_zero]; exact hs.paths hf hx
  | succ j ih =>
    have hc : ContDiffAt ℝ 1 (fun z => pathOf p e (readStep n f j z)) x := by
      by_cases hj : J p e ≤ j ∧ keeps n j
      · have hl : ContDiffAt ℝ 1 (⇑(coeffCL j ∘L activeHigh p n e)) x :=
          (coeffCL j ∘L activeHigh p n e).contDiff.contDiffAt
        refine h.increment_smooth g.parameter (g.column j hj.1).toStepGate
          (n := n) (T := ⇑timeCL) (W₀ := readStep n f j) timeCL.contDiff.contDiffAt hl ih ?_ ?_ ?_
        · filter_upwards [(wide_open p e).eventually_mem hx] with z hz using (hf.extended hz j).continuous
        · filter_upwards [(wide_open p e).eventually_mem hx] with z hz using wide_step hz
        · filter_upwards [(wide_open p e).eventually_mem hx] with z hz using hf.mixed hz hj
      refine (contDiffAt_const (c := pathOf p e 0)).congr_of_eventuallyEq ?_
      filter_upwards [(wide_open p e).eventually_mem hx] with z hz
      rw [hf.inactive hz hj]
    refine (ih.add hc).congr_of_eventuallyEq ?_
    filter_upwards [(wide_open p e).eventually_mem hx] with z hz
    rw [readPrefix_succ]
    exact pathOf_add (hf.extended hz j).continuous (hf.continuous hz j)

end WideSteps


end FoldManifolds
