module
public import Solution.Differentiation.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Every parameter column solves the linearized mild problem
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}

variable {U : Set D} {B : D → Path}

def pathColumn (B : D → Path) (x : D) (t : ℝ) := fderiv ℝ (fun z => B z t) x

theorem ForceJets.parameter_path (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (he' : e ≤ 1) (hb : ∀ᶠ y in 𝓝 x, Extended p n e (past p e) (last p e) (B y))
    (hd : ∀ t ∈ stepInterval p e, DifferentiableAt ℝ (fun y => B y t) x) (u : D) :
    VarPath p n e (B x) 0 (fun t => pathColumn B x t u) := by
  let T := (coeffCL 0).smulRight u
  let F := fun v : W => T v + x
  have hdF : HasFDerivAt F T 0 := T.hasFDerivAt.add_const _
  have heF : F 0 = x := by simp [F]
  have ht : T (axis 0) = u := by
    change (axis 0 0) • u = u
    simp
  have hv := hb.filter_mono (show Tendsto F (𝓝 0) (𝓝 x) by
    simpa only [heF] using hdF.continuousAt.tendsto)
  have hc (r : ℝ) (hr : r ∈ stepInterval p e) :
      HasFDerivAt (fun v => B (F v) r) (pathColumn B x r ∘L T) 0 := by
    have hy : HasFDerivAt (fun y => B y r) (pathColumn B x r) (F 0) := by
      rw [heF]; exact (hd _ hr).hasFDerivAt
    exact hy.comp _ hdF
  have hh := h.derivative_path he he' (Z := B ∘ F) hv
    (hc _ (left_mem_Icc.mpr (h.interval he).le)) (axis 0)
  simp only [Function.comp_apply,heF] at hh
  refine hh.congr ?_
  intro r hr
  dsimp only
  rw [(hc _ hr).fderiv,ContinuousLinearMap.comp_apply,ht]

structure PathFamily (p : Data) (n : ℕ) (e : ℝ) (U : Set D) (B : D → Path) : Prop where
  openSet : IsOpen U
  evolves : ∀ x ∈ U, Extended p n e (past p e) (last p e) (B x)
  smooth : ∀ x ∈ U, ContDiffAt ℝ 1 (fun z => pathOf p e (B z)) x

theorem WideSteps.family (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
    (h : ForceJets p l K b C M) (g : ChainGate p l b C M e H N R) (j : ℕ) :
    PathFamily p n e (wideSet p e) (readPrefix p n e f j) :=
  ⟨wide_open _ _,fun _ hx => hf.extended hx j,fun _ hx => hf.smooth hs h g hx j⟩

namespace PathFamily
variable (hf : PathFamily p n e U B)
include hf

theorem fixed (hx : x ∈ U) (ht : t ∈ stepInterval p e) :
    ContDiffAt ℝ 1 (fun y => B y t) x := by
  let T : StepPath p e →L[ℝ] E := ContinuousMap.evalCLM ℝ ⟨t,ht⟩
  refine (T.contDiff.contDiffAt.comp x (hf.smooth x hx)).congr_of_eventuallyEq ?_
  filter_upwards [hf.openSet.eventually_mem hx] with y hy
  exact (pathOf_apply (hf.evolves y hy).continuous ⟨t,ht⟩).symm

theorem variation (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (he' : e ≤ 1) (hx : x ∈ U) (u : D) :
    VarPath p n e (B x) 0 (fun t => pathColumn B x t u) :=
  h.parameter_path he he'
    ((hf.openSet.eventually_mem hx).mono hf.evolves)
    (fun _ ht => (hf.fixed hx ht).differentiableAt one_ne_zero) u

end PathFamily

end FoldManifolds
