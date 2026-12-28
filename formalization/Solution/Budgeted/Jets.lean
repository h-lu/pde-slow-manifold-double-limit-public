module
public import Solution.Budgeted.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix jets and compatible initial velocities from the fixed exponent
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}

theorem BandChain.le_one (g : BandChain p l b C M e H N R) : e ≤ 1 :=
  g.initial.parameter.2.trans (by norm_num)

theorem WideSteps.band_family (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
    (h : ForceJets p l K b C M) (g : BandChain p l b C M e H N R) (j : ℕ) :
    PathFamily p n e (wideSet p e) (readPrefix p n e f j) :=
  ⟨wide_open _ _,fun _ hx => hf.extended hx j,fun _ hx => hf.band_smooth hs h g hx j⟩

theorem WideSteps.band_initial_compatible (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
    (h : ForceJets p l K b C M) (g : BandChain p l b C M e H N R) (hx : x ∈ wideSet p e) (j : ℕ) :
    let B := readPrefix p n e f j x
    Compatible p e (B (past p e)) (evalForce p n e B (past p e)) (initialVelocity p n e f j x) := by
  have hl := h.interval g.parameter
  have hi := (hf.start _ hx.2).evolution.compatible (hs.velocity hx.2) hl (left_mem_Icc.mpr hl.le)
  exact hi.shift (Nat.succ_pos j) ((hf.paths x hx).retained_past
    ⟨g.parameter.1,g.le_one⟩ (Nat.le_succ j))

theorem WideSteps.band_initial_cont (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
    (h : ForceJets p l K b C M) (g : BandChain p l b C M e H N R) (j : ℕ) :
    ContinuousOn (initialVelocity p n e f j) (wideSet p e) := by
  have ht := left_mem_Icc.mpr (h.interval g.parameter).le
  have hv : ContinuousOn (fun x : D => startVelocity p n e f x.snd (past p e)) (wideSet p e) :=
    fun _ hx => ((((hs _ ht _ hx.2).continuousAt_fderiv one_ne_zero).comp
      (f := fun x : D => par (past p e) x.snd) (par_continuous continuous_const labelCL.continuous).continuousAt).clm_apply
      continuousAt_const).continuousWithinAt
  have hz : PathFamily p n e (wideSet p e) (fun x => started p n e f x.snd) :=
    ⟨wide_open _ _,fun _ hx => hf.start _ hx.2,fun _ hx => hs.paths hf hx⟩
  have hb := hf.band_family hs h g j
  exact (hv.add ((hb.force_cont h g.parameter ht).sub (hz.force_cont h g.parameter ht))).sub
    ((fluxCut p e (j+1)).continuous.comp_continuousOn
      ((show ContinuousOn (fun x => readPrefix p n e f j x (past p e)) (wideSet p e) from
        fun _ hx => (hb.fixed hx ht).continuousAt.continuousWithinAt).sub
        (fun _ hx => (hz.fixed hx ht).continuousAt.continuousWithinAt)))

theorem WideSteps.band_velocities (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
    (h : ForceJets p l K b C M) (g : BandChain p l b C M e H N R) :
    ∃ F, Velocities p n e f F := by
  choose! F hv hv₀ using fun j x (hx : x ∈ wideSet p e) =>
    h.variation g.parameter (hf.extended hx j).continuous n 1 (initialVelocity p n e f j x)
  refine ⟨F,fun j x hx => h.velocity g.parameter g.le_one (hf.extended hx j) (hv j x hx) ?_,
    hv,fun j => ?_⟩
  · rw [hv₀ _ _ hx]; exact hf.band_initial_compatible hs h g hx j
  · have hb := hf.band_family hs h g j
    exact h.joint_column g.parameter g.le_one hb.evolves (hv j) (fun _ hx =>
      (hb.fixed hx (left_mem_Icc.mpr (h.interval g.parameter).le)).continuousAt.continuousWithinAt)
      ((hf.band_initial_cont hs h g j).congr (fun _ hx => hv₀ j _ hx))

theorem WideSteps.band_jets (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
    (h : ForceJets p l K b C M) (g : BandChain p l b C M e H N R) :
    ∃ F, PrefixJets p n e f F := by
  obtain ⟨F,hv⟩ := hf.band_velocities hs h g
  have hb := hf.band_family hs h g
  exact ⟨F,hf,hb,hv,h.interval g.parameter,
    fun j => hf.operators h g.parameter g.le_one (hb j),
    fun j _ hx => (hb j).variation h g.parameter g.le_one hx⟩


end FoldManifolds

