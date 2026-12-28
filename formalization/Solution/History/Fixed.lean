module
public import Solution.History.Space
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted history fixed points on closed invariant sets
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {α q₀ : ℝ} {V : Set Phase} {T : History → History}

def Stays (V : Set Phase) (u : History) := ∀ t, u t ∈ V

def HasGrowth (α : ℝ) (u : History) := ∃ M, HistBound α M u

theorem hasGrowth_grow (α : ℝ) (x : HistSpace) : HasGrowth α (grow α x) := ⟨_,grow_bound _ _⟩

theorem history_fixed (hV : IsClosed V) (hz : 0 ∈ V)
    (hq : q₀ ∈ Ico (0:ℝ) 1)
    (hT : ∀ u, HasGrowth α u → Stays V u → HasGrowth α (T u) ∧ Stays V (T u))
    (hL : ∀ u v, HasGrowth α u → Stays V u → HasGrowth α v → Stays V v →
      ∀ M, HistBound α M (u-v) → HistBound α (q₀*M) (T u - T v)) :
    ∃ u, HasGrowth α u ∧ Stays V u ∧ T u = u := by
  let S := {x : HistSpace | Stays V (grow α x)}
  have hc : IsClosed S := by
    rw [show S = ⋂ t, (fun x : HistSpace => grow α x t) ⁻¹' V by
      ext x; simp only [mem_iInter,S,Stays,mem_preimage,mem_ofPred_eq]]
    exact isClosed_iInter fun t => hV.preimage (grow_continuous _ t)
  have hn : (0:HistSpace) ∈ S := by
    change Stays V (grow α 0); rw [grow_zero]; exact fun _ => hz
  let : CompleteSpace S := hc.completeSpace_coe
  let : Nonempty S := ⟨⟨0,hn⟩⟩
  have hm (x : S) : ∃ y : S, grow α y = T (grow α x) := by
    obtain ⟨⟨_,h⟩,hs⟩ := hT _ (hasGrowth_grow _ _) x.property
    obtain ⟨y,hy⟩ := h.realize
    exact ⟨⟨y,show Stays V (grow α y) from hy.symm ▸ hs⟩,hy⟩
  choose f hf using hm
  have ht : ContractingWith ⟨q₀,hq.1⟩ f := by
    refine ⟨hq.2,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hd := hL _ _ (hasGrowth_grow _ _) x.property (hasGrowth_grow _ _) y.property
      _ (grow_dist α x y)
    rw [← hf x,← hf y,← grow_sub] at hd
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm]
    exact grow_iff.mp hd
  let x := ht.fixedPoint f
  exact ⟨_,hasGrowth_grow α x,x.property,(hf x).symm.trans
    (congrArg (fun y : S => grow α y) ht.fixedPoint_isFixedPt)⟩

theorem history_unique {u v : History} (hu : HasGrowth α u) (hv : HasGrowth α v)
    (hq : q₀ < 1) (hL : ∀ M, HistBound α M (u-v) → HistBound α (q₀*M) (u-v)) :
    u = v := by
  obtain ⟨_,hu⟩ := hu
  obtain ⟨_,hv⟩ := hv
  have h := (hu.sub hv).absorb (N := 0) hq (fun _ he => by rw [zero_add]; exact hL _ he)
  rwa [zero_div,HistBound.zero_iff,sub_eq_zero] at h


end FoldManifolds
