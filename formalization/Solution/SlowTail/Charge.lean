module
public import Solution.SlowTail.Load
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A block of increments decays at the rate of its first slow row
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

namespace IncrementData
variable (h : IncrementData p n e E₀ c y₀ Z G₀)
include h


theorem block (hh : 1/2 < p.h) (he : 0 < e) (hL : 0 < p.L) (hi : i ∈ Icc (-p.h) p.h)
    (hm : J p e ≤ m) (hr : m ≤ r) (ht : t ∈ stepInterval p e) (ht₀ : 0 ≤ t) :
    Real.exp (slowRate p e m*t)*‖obs p i (partialPath Z G₀ r t - partialPath Z G₀ m t)‖ ≤
      E₀*blockCoeff p*(m:ℝ)^(i-p.h)*‖y₀‖ := by
  have hU := h.cost
  have h₀ := lengthFactor_pos p
  rw [partialPath_diff _ _ hr,← obsCL_apply hi.2,map_sum,
    ← Real.norm_of_nonneg (Real.exp_pos _).le,← norm_smul,Finset.smul_sum]
  refine (sum_increments hh ((J_pos p e).trans_le hm) (U := E₀*(lengthFactor p*(m:ℝ)^(i-p.h)))
    (by positivity) y₀ _ (fun j hj => h.load he hL hi hm hj.1 ht ht₀)).trans_eq ?_
  unfold blockCoeff
  ring

theorem terminal (he : 0 ≤ e) (_hm : J p e ≤ m) (hr : m ≤ r)
    (hj : e*μ p j < slowRate p e m) :
    (partialPath Z G₀ r (last p e) - partialPath Z G₀ m (last p e)).snd j = 0 := by
  rw [partialPath_diff _ _ hr]
  change slowRow j _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have ht := h.inc k
  split at ht
  · have hl := (Finset.mem_Ico.mp hk).1
    have ha : slowGap p e k j < 0 := sub_neg.mpr (hj.trans_le (slowRate_mono p he hl))
    have hn : j ≠ k := by
      rintro rfl
      exact (lt_irrefl _ (hj.trans_le (slowRate_mono p he hl)))
    have hb := (ht.1.data.2 j).2 hn
    rw [edgeSlow,edge,ite_eq_right (not_le.mpr ha)] at hb
    exact hb
  rw [ht,Pi.zero_apply,map_zero]

end IncrementData

end FoldManifolds
