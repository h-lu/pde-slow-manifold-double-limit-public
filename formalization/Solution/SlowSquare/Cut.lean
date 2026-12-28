module
public import Solution.SlowSquare.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the slow cutoff, including after the actual first exit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}

structure SlowBranch (p : Data) (n : ℕ) (e a l u : ℝ) (x : ℝ → X) : Prop where
  ode : Diffusion (slowRate p e) l u x (feedback p n e a x)
  bound : ∀ t ∈ Icc l u, ‖restoreSlow p e x t‖ ≤ slowWidth p

theorem SlowBranch.restrict (h : SlowBranch p n e a l u x) (hl : l ≤ r)
    (hr : r ≤ s) (hs : s ≤ u) : SlowBranch p n e a r s x :=
  ⟨h.ode.restrict hl hr hs, fun _ ht => h.bound _ (Icc_subset_Icc hl hs ht)⟩

theorem SlowBranch.cont (h : SlowBranch p n e a l u x) :
    ContinuousOn (restoreSlow p e x) (Icc l u) :=
  ((flatLI.continuous.comp (show Continuous (clock p e) by unfold clock; fun_prop)).continuousOn).add
    h.ode.cont

namespace SlowBox
variable (h : SlowBox p e a)
include h

theorem branch (hl : past p e ≤ l) (hu : u ≤ last p e)
    (hy : Extended p n e l u Y) (hs : ‖(Y l).snd‖ ≤ p.d/2) :
    SlowBranch p n e a l u (sPart Y) := by
  obtain ⟨F,hF,hf⟩ := hy
  have h₀ : 0 ≤ a*productScale p*slowWidth p*slowWidth p :=
    mul_nonneg (mul_nonneg (mul_nonneg h.ha (productScale_nonneg _)) h.wpos.le) h.wpos.le
  have ha := ((Area.constant h₀ l u).mono (h.cost hl hu)).majorize hF.1 hF.slow_heat.load.norm
    (fun t ht => ⟨norm_nonneg _,h.cut_load (Icc_subset_Icc hl hu ht) (hf t ht).2⟩)
  have hw (t : ℝ) (ht : t ∈ Icc l u) : ‖(Y t).snd‖ ≤ p.d := by
    have hm := hF.slow_heat.forward_norm (slowRate_nonneg p h.he.1.le) ht ha
    change ‖(Y t).snd‖ ≤ ‖(Y l).snd‖ + p.d/4 at hm
    linarith [h.hd]
  refine ⟨hF.slow_heat.congr (fun _ _ => rfl) ?_,fun t ht => h.size (Icc_subset_Icc hl hu ht)
    ((hw t ht).trans (by linarith [h.hd]))⟩
  intro t ht
  change feedback p n e a (sPart Y) t = (F t).snd
  rw [h.force (hf t ht).2]
  simp only [feedback,restoreSlow,sPart,cutPoint,pt_snd,cut_inside p h.cut h.hd (hw t ht)]

end SlowBox

end FoldManifolds
