module
public import Solution.Differentiation.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous time velocities for finite prefixes on the full step interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}

theorem ChainGate.le_one (g : ChainGate p l b C M e H N R) : e ≤ 1 :=
  g.initial.parameter.2.trans (by norm_num)

def startVelocity (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (w : W) : Path :=
  fun t => fderiv ℝ (starterMap p n e f) (par t w) (par 1 0)

theorem par_continuous {α : Type} [TopologicalSpace α] {a : α → ℝ} {v : α → W}
    (ha : Continuous a) (hv : Continuous v) : Continuous (fun z => par (a z) (v z)) := by
  have he : (fun z => par (a z) (v z)) = fun z => parTime (a z) + parLabel (v z) := by
    ext1 z
    change par _ _ = par (a z) 0 + par 0 (v z)
    rw [par_add,add_zero,zero_add]
  rw [he]; exact (parTime.continuous.comp ha).add (parLabel.continuous.comp hv)

theorem StartSmooth.velocity (hs : StartSmooth p n e f) (hw : ‖w‖ < 2*p.r) :
    TimeCurve (past p e) (last p e) (started p n e f w) (startVelocity p n e f w) := by
  have hc : Continuous (fun t : ℝ => par t w) := par_continuous continuous_id' continuous_const
  refine ⟨fun t ht => ((hs t ht _ hw).continuousAt.comp (f := fun t => par t w) hc.continuousAt).continuousWithinAt,
    fun t ht => ((((hs t ht _ hw).continuousAt_fderiv one_ne_zero).comp (f := fun t => par t w) hc.continuousAt).clm_apply
      continuousAt_const).continuousWithinAt,?_⟩
  intro t ht
  have hd : HasDerivAt (fun r => par r w) (par 1 0) t := by
    have he : (fun r => par r w) = (fun r => parTime r + par 0 w) := by
      ext1 r
      change par _ _ = par r 0 + par 0 w
      rw [par_add,add_zero,zero_add]
    rw [he]; exact parTime.hasDerivAt.add_const _
  exact ((hs _ (Ioo_subset_Icc_self ht) _ hw).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ hd

theorem PathFamily.force_cont {U : Set D} {B : D → Path} (hb : PathFamily p n e U B)
    (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e) :
    ContinuousOn (fun z => evalForce p n e (B z) t) U := by
  intro z hz
  exact ((h.rhs_smooth he ht n (B z t)).continuousAt.comp (f := fun y => (t,B y t))
    (continuousAt_const.prodMk (hb.fixed hz ht).continuousAt)).continuousWithinAt

def initialVelocity (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (j : ℕ) (x : D) :=
  let B := readPrefix p n e f j x
  let Z := started p n e f x.snd
  let t := past p e
  startVelocity p n e f x.snd t + (evalForce p n e B t - evalForce p n e Z t)
    - fluxCut p e (j+1) (B t-Z t)

theorem WideSteps.initial_compatible (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
    (h : ForceJets p l K b C M) (g : ChainGate p l b C M e H N R) (hx : x ∈ wideSet p e) (j : ℕ) :
    let B := readPrefix p n e f j x
    Compatible p e (B (past p e)) (evalForce p n e B (past p e)) (initialVelocity p n e f j x) := by
  have hl := h.interval g.parameter
  have hi := (hf.start _ hx.2).evolution.compatible (hs.velocity hx.2) hl (left_mem_Icc.mpr hl.le)
  exact hi.shift (Nat.succ_pos j) ((hf.paths x hx).retained_past
    ⟨g.parameter.1,g.le_one⟩ (Nat.le_succ j))

theorem WideSteps.initial_cont (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
    (h : ForceJets p l K b C M) (g : ChainGate p l b C M e H N R) (j : ℕ) :
    ContinuousOn (initialVelocity p n e f j) (wideSet p e) := by
  have ht := left_mem_Icc.mpr (h.interval g.parameter).le
  have hv : ContinuousOn (fun x : D => startVelocity p n e f x.snd (past p e)) (wideSet p e) :=
    fun _ hx => ((((hs _ ht _ hx.2).continuousAt_fderiv one_ne_zero).comp
      (f := fun x : D => par (past p e) x.snd) (par_continuous continuous_const labelCL.continuous).continuousAt).clm_apply
      continuousAt_const).continuousWithinAt
  have hz : PathFamily p n e (wideSet p e) (fun x => started p n e f x.snd) :=
    ⟨wide_open _ _,fun _ hx => hf.start _ hx.2,fun _ hx => hs.paths hf hx⟩
  have hb := hf.family hs h g j
  exact (hv.add ((hb.force_cont h g.parameter ht).sub (hz.force_cont h g.parameter ht))).sub
    ((fluxCut p e (j+1)).continuous.comp_continuousOn
      ((show ContinuousOn (fun x => readPrefix p n e f j x (past p e)) (wideSet p e) from
        fun _ hx => (hb.fixed hx ht).continuousAt.continuousWithinAt).sub
        (fun _ hx => (hz.fixed hx ht).continuousAt.continuousWithinAt)))

structure Velocities (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (F : ℕ → D → Path) : Prop where
  curve : ∀ j x, x ∈ wideSet p e →
    TimeCurve (past p e) (last p e) (readPrefix p n e f j x) (F j x)
  var : ∀ j x, x ∈ wideSet p e → VarPath p n e (readPrefix p n e f j x) 1 (F j x)
  joint : ∀ j, ContinuousOn (fun z : ℝ × D => F j z.2 z.1) (stepInterval p e ×ˢ wideSet p e)

theorem WideSteps.velocities (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
    (h : ForceJets p l K b C M) (g : ChainGate p l b C M e H N R) :
    ∃ F, Velocities p n e f F := by
  choose! F hv hv₀ using fun j x (hx : x ∈ wideSet p e) =>
    h.variation g.parameter (hf.extended hx j).continuous n 1 (initialVelocity p n e f j x)
  refine ⟨F,fun j x hx => h.velocity g.parameter g.le_one (hf.extended hx j) (hv j x hx) ?_,
    hv,fun j => ?_⟩
  · rw [hv₀ _ _ hx]; exact hf.initial_compatible hs h g hx j
  · have hb := hf.family hs h g j
    exact h.joint_column g.parameter g.le_one hb.evolves (hv j) (fun _ hx =>
      (hb.fixed hx (left_mem_Icc.mpr (h.interval g.parameter).le)).continuousAt.continuousWithinAt)
      ((hf.initial_cont hs h g j).congr (fun _ hx => hv₀ j _ hx))

end FoldManifolds
