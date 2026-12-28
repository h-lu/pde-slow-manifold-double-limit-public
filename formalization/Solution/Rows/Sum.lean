module
public import Solution.Rows.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A row-sum bound uniform in the number of mixed steps
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e M L D : ℝ} {m j k n : ℕ}

variable {U : ℝ} {v : ℕ → E} {b : ℕ → ℝ}

def rowSumCost (p : Data) := 4*seriesConstant p + 16

theorem rowSumCost_pos (p : Data) : 0 < rowSumCost p := by
  have hs : 0 ≤ seriesConstant p := Real.sqrt_nonneg _
  unfold rowSumCost; positivity

theorem OffRows.sum (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 < e)
    (hm : 0 < m) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hv : ∀ j ∈ Ico m n, OffRows p e j D (b j) (v j))
    (hb : ∑ j ∈ Finset.Ico m n, b j ^ 2 ≤ U^2) :
    ‖∑ j ∈ Finset.Ico m n, (v j - selectedSlow j (v j))‖ ≤
      rowSumCost p * D * logLoss p m + 2*U := by
  have h₁ := OffRows.sum_near hh hL he hm hD hU hv hb
  have h₂ := packet_sum hL he hm hD (v := fun j => selectRows (farFast p e j) (v j).fst)
    (fun j hj => (hv j hj).fast)
  have h₃ := packet_sum hL he hm hD (v := fun j => selectRows (farSlow j) (v j).snd)
    (fun j hj => (hv j hj).slow)
  simp_rw [row_partition p e]
  rw [sum_pair,Finset.sum_add_distrib]
  refine (norm_pt_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  have hs : 0 ≤ seriesConstant p := Real.sqrt_nonneg _
  have ht := mul_le_mul_of_nonneg_left (log2_lower hm)
    (show 0 ≤ D*seriesConstant p*(m:ℝ)^(-deltaH p) by positivity)
  unfold rowSumCost logLoss
  linarith only [ht]

theorem OffRows.centered (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 < e)
    (hm : 0 < m) (hD : 0 ≤ D) (hv : ∀ j ∈ Ico m n, OffRows p e j D 0 (v j)) :
    ‖∑ j ∈ Finset.Ico m n, (v j - selectedSlow j (v j))‖ ≤ rowSumCost p * D * logLoss p m := by
  simpa using OffRows.sum hh hL he hm hD (le_refl (0:ℝ)) (b := fun _ => 0) hv (by simp)

theorem selectedSlow_sum (s : Finset ℕ) (v : ℕ → E) :
    ‖∑ j ∈ s, selectedSlow j (v j)‖^2 = ∑ j ∈ s, |(v j).snd j|^2 := by
  simp_rw [selectedSlow,← selectRows_single]
  rw [sum_pair,Finset.sum_const_zero,pt_slow_norm]
  exact slow_orthogonal s _

theorem OffRows.total {A : ℝ} (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 < e)
    (hm : 0 < m) (hD : 0 ≤ D) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hv : ∀ j ∈ Ico m n, OffRows p e j D (b j) (v j))
    (hb : ∑ j ∈ Finset.Ico m n, b j ^ 2 ≤ U^2)
    (ha : ∑ j ∈ Finset.Ico m n, |(v j).snd j|^2 ≤ A^2) :
    ‖∑ j ∈ Finset.Ico m n, v j‖ ≤ rowSumCost p * D * logLoss p m + 2*U + A := by
  have h := OffRows.sum hh hL he hm hD hU hv hb
  rw [Finset.sum_sub_distrib] at h
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add h (le_of_sq_le_sq ((selectedSlow_sum _ v).trans_le ha) hA))


end FoldManifolds

