module
public import Solution.Prefix.Rows
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Observation sums and preservation of the fluctuation constraints
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n k : ℕ} {e τ : ℝ} {Z : Path} {Y : ℕ → Path} {v : X}

def atObservation (τ : ℝ) (v : X) (Z : Path) (Y : ℕ → Path) :=
  Z τ + pt 0 v + ∑' j, centered τ v Y j

theorem partialPath_at (hk : 0 < k) (τ : ℝ) (v : X) (Z : Path) (Y : ℕ → Path) :
    partialPath Z Y k τ = Z τ + pt 0 (P k v) + ∑ j ∈ Finset.range k, centered τ v Y j := by
  have hu : pt 0 (P k v) = ∑ j ∈ Finset.range k, pt 0 (v j • axis j) := by
    rw [P_sum hk]
    exact map_sum ptSlow (fun j => v j • axis j) (Finset.range k)
  simp only [partialPath,Pi.add_apply,Finset.sum_apply,hu,centered,Finset.sum_sub_distrib]
  abel

theorem partialPath_tendsto (h : Summable (centered τ v Y)) (Z : Path) :
    Tendsto (fun k => partialPath Z Y k τ) atTop (𝓝 (atObservation τ v Z Y)) := by
  have ht := (ptSlow.continuous.tendsto v).comp (P_tendsto v)
  refine ((tendsto_const_nhds (x := Z τ) |>.add ht).add h.hasSum.tendsto_sum_nat).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (partialPath_at hk τ v Z Y).symm

theorem fluc_of_limit {f : ℕ → E} {x : E} (ht : Tendsto f atTop (𝓝 x))
    (h : ∀ k, fluc n (f k)) : fluc n x := by
  have hf := (fastCL.continuous.tendsto x).comp ht
  have hs := (slowCL.continuous.tendsto x).comp ht
  have hb := (bMeanCL.continuous.tendsto x).comp ht
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact tendsto_nhds_unique ((projectionCL n).continuous.continuousAt.tendsto.comp hf)
      (hf.congr (fun k => (h k).1.1.symm))
  · exact tendsto_nhds_unique ((projectionCL n).continuous.continuousAt.tendsto.comp hs)
      (hs.congr (fun k => (h k).1.2.symm))
  · exact tendsto_nhds_unique hb (tendsto_const_nhds.congr (fun k => (h k).2.symm))

theorem Increments.fluc_limit (h : Increments p n e τ v Z Y)
    (hz : Extended p n e (past p e) (last p e) Z)
    (ht : τ ∈ stepInterval p e) (hs : Summable (centered τ v Y)) :
    fluc n (atObservation τ v Z Y) :=
  fluc_of_limit (partialPath_tendsto hs Z) fun k => (h.extended hz k).fluc ht

theorem atObservation_tail (hk : 0 < k) (hs : Summable (centered τ v Y)) (Z : Path) :
    atObservation τ v Z Y - partialPath Z Y k τ - pt 0 (v - P k v) =
      ∑' j, centered τ v Y (j+k) := by
  have ht : pt 0 (v - P k v) = pt 0 v - pt 0 (P k v) := ptSlow.map_sub _ _
  rw [atObservation,← hs.sum_add_tsum_nat_add k,partialPath_at hk τ v,ht]
  abel


end FoldManifolds
