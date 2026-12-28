module
public import Solution.SlowTail.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing the low-coordinate bound to the infinite sum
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
variable {k₀ z z' : ℕ} {G₀ : ℕ → Path} {U V₀ D₀ C₀ c a₀ : ℝ}
  {f' : Frame} {ν : ℕ → ℝ} {x₀ f₀ : ℝ → X} {y₀ : X}

theorem Construction.slow_tail (hc : Construction p n e A k f) (g : CutDomain p l K b C)
    (he : e ∈ Ioc 0 p.b) (hE : 0 ≤ E₀) (hs : OneStep p n e E₀ c)
    (hw : w ∈ ballN n (2*p.r)) (hi : i ∈ Icc (-p.h) p.h)
    (hm : J p e ≤ m) (hk : 0 < k₀) (hkm : 2*k₀ ≤ m) :
    ‖P k₀ (lower p i (f.ψ (par 0 w) - meanPath p e 0 - prefixPath p e f (par 0 w) m 0).snd)‖ ≤
      tailPrice p l b C e E₀ * (m:ℝ)^(i-p.h-2)*‖high p e w‖ := by
  have ht : (0:ℝ) ∈ Icc 0 (horizon p e) :=
    ⟨le_rfl,by have := g.entry; have := he.1; unfold horizon; positivity⟩
  have hp := hc.2 (par 0 w) ⟨ht,hw⟩
  have hz := (hc.1 _ (low_mem hw _ _) (low_idem _ _ _)).1
  have ha : IncrementData p n e E₀ c (high p e w) (f.start (low p e w)) (f.inc (par 0 w)) :=
    ⟨hs,hz,hp.increments,ht,hE⟩
  let T := (projectionCL k₀) ∘L lowerCL hi.2 ∘L slowCL
  have hh := (partialPath_tendsto hp.centered.summable (f.start (low p e w))).sub_const
    (prefixPath p e f (par 0 w) m 0)
  rw [show meanPath p e 0 = meanPath p e (par 0 w).fst from rfl,hp.sum]
  refine le_of_tendsto ((T.continuous.tendsto _).comp hh).norm ?_
  filter_upwards [eventually_ge_atTop m] with r hr using ha.projected g he hi hm hr hk hkm

end FoldManifolds

