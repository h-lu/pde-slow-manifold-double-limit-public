module
public import Solution.Continuation.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of the prescribed scalar test to the full equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}

def RowTest (p : Data) (n : ℕ) (e H ζ : ℝ) :=
  ∀ j, J p e ≤ j → keeps n j → ∀ k, keeps n k → |fastGap p e j k| < ζ*e*j →
  ∀ Y : Path, ContinuousOn Y (stepInterval p e) → (∀ t ∈ stepInterval p e, fluc n (Y t)) →
    RowFactor (past p e) (last p e) (fastGap p e j k) H
      (fun t => fastDiagonal p n e k t (Y t))

theorem fluc.restrict (h : fluc m x) (n : ℕ) : fluc n (restrictPair n x) := by
  refine ⟨⟨P_idem _ _,P_idem _ _⟩,?_⟩
  change P n x.snd 0 = 0
  rw [P_apply]
  split
  · exact h.2
  · rfl

namespace ForceJets

variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
include h he

theorem row_test_finite (hn : 0 < n) (hr : RowCost p n e H ζ) : RowTest p n e H ζ := by
  intro j hj hj' k hk hg Y hc hy
  refine ⟨h.fastDiagonal_path he hc n k,fun a ha u hu hd => ?_⟩
  obtain ⟨d,h₁,_,h₂⟩ := hr j ⟨hj,hj'.resolve_left hn.ne'⟩ k (hk.resolve_left hn.ne')
    hg Y hc hy a ha u hu hd
  refine le_of_eq_of_le (congrArg Real.exp (intervalIntegral.integral_congr ?_)) h₂
  intro r hr
  have hi := uIcc_subset_Icc ha hu hr
  exact congrArg (· - fastGap p e j k) ((h.fast_row_derivative he hi n k _).unique (h₁ r hi))

theorem row_test (hr : ∀ n, 0 < n → RowCost p n e H ζ) (n : ℕ) :
    RowTest p n e H ζ := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · intro j hj _ k _ hg Y hc hy
    refine ⟨h.fastDiagonal_path he hc pde k,fun a ha u hu hd => ?_⟩
    let D := fun m t => fastDiagonal p m e k t (restrictPair m (Y t)) - fastGap p e j k
    let d := fun t => fastDiagonal p pde e k t (Y t) - fastGap p e j k
    have hc' (m : ℕ) := (restrictPair m).continuous.comp_continuousOn hc
    have hD (m : ℕ) : ContinuousOn (D m) (stepInterval p e) :=
      (h.fastDiagonal_path he (hc' m) m k).sub continuousOn_const
    have hd' : ContinuousOn d (stepInterval p e) :=
      (h.fastDiagonal_path he hc pde k).sub continuousOn_const
    have hlim : TendstoUniformlyOn D d atTop (stepInterval p e) := by
      refine continuous_convergence_uniform isCompact_Icc hd' fun t ht => ?_
      have hy' := (hc t ht).tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)))
      have h₁ := h.rank_jac he tendsto_fst ht
        (tendsto_snd.mono_right nhdsWithin_le_nhds) (tendsto_snd.eventually self_mem_nhdsWithin)
        (rank_restrict tendsto_fst hy') (tendsto_const_nhds (x := ((0:ℝ),fastUnit k)))
      exact (((fastRow k).continuous.tendsto _).comp h₁).sub_const _
    have hi := uIcc_subset_Icc ha hu
    have hlim' := (hlim.mono hi).tendsto_intervalIntegral_of_continuousOn (μ := volume)
      (Eventually.of_forall fun i => (hD i).mono hi)
    apply le_of_tendsto hlim'.rexp
    filter_upwards [eventually_gt_atTop j,eventually_gt_atTop k] with m hm hm'
    have hp : 0 < m := Nat.zero_le j |>.trans_lt hm
    exact (h.row_test_finite he hp (hr _ hp) j hj (.inr hm) k (.inr hm') hg _
      (hc' m) (fun t ht => (hy t ht).restrict m)).cost a ha u hu hd
  · exact h.row_test_finite he hn (hr _ hn)

end ForceJets

end FoldManifolds

