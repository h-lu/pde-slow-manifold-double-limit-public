module
public import Solution.History.FirstDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bootstrap for derivatives in all four spectral weights
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {Y L σ M B : ℝ} {S : Set D} {x z : D} {k : ℕ}
  {F : Phase × D → Phase} {u : D → History}

def pastScale (σ L M : ℝ) : ℕ → ℝ
  | 0 => linearCost σ L 1 M
  | k+1 =>
    let C := pastScale σ L M k
    let N := traceScale M (C+1) k
    C + variationScale σ L N k * (1+2^(k+1)*N)

theorem pastScale_step (hσ : 0 < σ) (hl : L < σ) (hm : 0 ≤ M) (k : ℕ) :
    linearCost σ L 1 M ≤ pastScale σ L M k ∧ pastScale σ L M k ≤ pastScale σ L M (k+1) := by
  induction k with
  | zero =>
    have hh := linearCost_nonneg hσ hl zero_le_one hm
    have hn := traceScale_nonneg hm (add_nonneg hh zero_le_one) 0
    have hv := variationScale_nonneg hσ hl hn 0
    exact ⟨le_rfl,le_add_of_nonneg_right (mul_nonneg hv
      (add_nonneg zero_le_one (mul_nonneg (by norm_num) hn)))⟩
  | succ k ih =>
    have hh := (linearCost_nonneg hσ hl zero_le_one hm).trans (ih.1.trans ih.2)
    have hn := traceScale_nonneg hm (add_nonneg hh zero_le_one) (k+1)
    have hv := variationScale_nonneg hσ hl hn (k+1)
    exact ⟨ih.1.trans ih.2,le_add_of_nonneg_right (mul_nonneg hv
      (add_nonneg zero_le_one (mul_nonneg (by positivity) hn)))⟩

theorem traceOp_left (h : HistJet S σ k 0 M (traceOp F u)) :
    HistJet S σ k 0 M (leftOp F u) := by
  let T : ((Phase × D) →L[ℝ] Phase) →L[ℝ] Phase →L[ℝ] Phase := (ContinuousLinearMap.inl ℝ Phase D).precomp Phase
  have ht : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro d
    rw [one_mul]
    simpa only [ContinuousLinearMap.norm_inl,mul_one] using!
      d.opNorm_comp_le (ContinuousLinearMap.inl ℝ Phase D)
  exact (h.map T).mono le_rfl (mul_le_of_le_one_left h.nn ht)

theorem traceOp_right (hσ : 0 ≤ σ) (h : HistJet S σ k 0 M (traceOp F u)) (d : D) :
    HistJet S σ k σ ((1+2^(k+1)*M)*‖d‖) (fun x t => rightOp F u x t d) := by
  have hh := h.apply (HistJet.const (k := k) hσ hσ ((ContinuousLinearMap.inr ℝ Phase D) d))
  rw [zero_add,ContinuousLinearMap.inr_apply,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    at hh
  exact hh.mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (norm_nonneg _))

theorem WeightRange.reduce (hw : WeightRange p σ σ 2) (hk : k ≤ 2) : WeightRange p σ σ k := by
  interval_cases k
  · exact hw.trim.trim
  · exact hw.trim
  · exact hw

namespace SmoothPast
variable (h : SmoothPast p Y L σ M S F) (hu : SolvesPast p Y σ S F u)
include h hu

theorem bootstrap (hk : k ≤ 3) :
    ∀ i : ℕ, i < k → ∀ d, HistJet S σ i σ (pastScale σ L M k*‖d‖)
      (fun x t => pastDerivative u x t d) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have hσ := h.range.pos
    have hl := h.lip.2
    have hm := h.jets.nn
    have hw := h.range.reduce (show k ≤ 2 by omega)
    have hp := pastScale_step hσ hl hm k
    have hh := (linearCost_nonneg hσ hl zero_le_one hm).trans hp.1
    have hn := traceScale_nonneg hm (add_nonneg hh zero_le_one) k
    have hi := ih (by omega)
    have ht : HistJet S σ k 0 (traceScale M (pastScale σ L M k+1) k) (traceOp F u) := by
      refine trace_jet (a := fun x t => (pastDerivative u x t).prod (ContinuousLinearMap.id ℝ D))
        h.convex h.domain (h.jets.derivative.mono (by omega) le_rfl)
        (fun _ hx => hu.trace_mem hx) (fun _ hx => hu.trace_cont hx) (by positivity)
        (fun x hx z hz => (h.trace_difference hu hx hz).mono le_rfl
          (mul_le_mul_of_nonneg_right (add_le_add_left hp.1 _) (norm_nonneg _)))
        (fun x hx t => ((h.derivative hu hx).1 t).prodMk (hasFDerivAt_id _)) (fun i hi' d => ?_)
      rw [add_mul,one_mul]
      exact (hi i hi' d).pair (HistJet.const hσ.le hσ.le d)
    intro i hi' d
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt|rfl
    · exact (hi i hlt d).mono le_rfl (mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _))
    · have hd := variation_jet h.open_set h.convex hw hl (fun _ hx => h.left_bound hu hx)
        (traceOp_left ht) (traceOp_right hσ.le ht d)
        ((initialMean_bound d).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)))
        (fun _ hx => (h.derivative hu hx).2 d)
      rw [pastScale,add_mul]
      exact hd.mono le_rfl (by rw [← mul_assoc]; exact le_add_of_nonneg_left (by positivity))

end SmoothPast

end FoldManifolds
