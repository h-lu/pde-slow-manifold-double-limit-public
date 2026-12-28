module
public import Solution.History.Stable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two history integrals in each of the four differentiability weights
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {t r α β M N σ : ℝ} {f : ℝ → ℝ} {F : History}

def pastLow (f : ℝ → ℝ) (t : ℝ) := ∫ r in (0:ℝ)..min t 0, f r

theorem pastLow_cont (hf : Continuous f) : Continuous (pastLow f) :=
  (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0).comp
    (continuous_id'.min continuous_const)

theorem pastLow_norm (ha : 0 < α) (hf : HistBound α M f) (t : ℝ) :
    ‖pastLow f t‖ ≤ M/α * historyWeight α t := by
  have hi : Continuous (fun r => M * Real.exp (-α*r)) := by fun_prop
  rw [pastLow,intervalIntegral.integral_symm,norm_neg]
  refine (intervalIntegral.norm_integral_le_of_norm_le (min_le_right t 0)
    (Eventually.of_forall fun r hr => ?_) (hi.intervalIntegrable _ _)).trans ?_
  · simpa only [historyWeight,min_eq_left hr.2] using hf.bound r
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left Real.exp
      (neg_ne_zero.mpr ha.ne'),integral_exp,mul_zero,Real.exp_zero,smul_eq_mul,inv_neg]
    change M * (-α⁻¹ * (1-historyWeight α t)) ≤ _
    rw [div_eq_mul_inv]
    linarith [show 0 ≤ M*α⁻¹ from mul_nonneg hf.nonneg (inv_nonneg.mpr ha.le)]

theorem HistBound.fst (hf : HistBound α M F) : HistBound α M (fun t => (F t).1) :=
  ⟨hf.cont.fst,hf.nonneg,fun t => (norm_fst_le _).trans (hf.bound t)⟩

theorem HistBound.snd (hf : HistBound α M F) : HistBound α M (fun t => (F t).2) :=
  ⟨hf.cont.snd,hf.nonneg,fun t => (norm_snd_le _).trans (hf.bound t)⟩

def historyIntegral (p : Data) (F : History) : History :=
  fun t => (pastLow (fun r => (F r).1) t,pastHigh p (fun r => (F r).2) t)

/-- The first and the last admissible growth rates can share the same denominator. -/
structure WeightGap (p : Data) (σ α : ℝ) : Prop where
  pos : 0 < σ
  low : σ ≤ α
  high : σ ≤ μ p 1 - α

namespace WeightGap
variable (h : WeightGap p σ α)
include h

theorem alpha_pos : 0 < α := h.pos.trans_le h.low
theorem alpha_lt : α < μ p 1 := sub_pos.mp (h.pos.trans_le h.high)

theorem integral_bound (hf : HistBound α M F) : HistBound α (M/σ) (historyIntegral p F) := by
  refine ⟨(pastLow_cont hf.fst.cont).prodMk (pastHigh_cont h.alpha_lt hf.snd),
    div_nonneg hf.nonneg h.pos.le,fun t => ?_⟩
  rw [Prod.norm_def]
  exact max_le ((pastLow_norm h.alpha_pos hf.fst _).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hf.nonneg h.pos h.low) (historyWeight_pos _ _).le))
    ((pastHigh_norm h.alpha_lt hf.snd _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hf.nonneg h.pos h.high) (historyWeight_pos _ _).le))

end WeightGap

theorem four_gaps (p : Data) (hL : 0 < p.L) {k : ℕ} (hk : k ∈ Icc 1 4) :
    WeightGap p (μ p 1/5) (k*(μ p 1/5)) := by
  have hm := μ_pos p hL (by decide : 0 < 1)
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk.1
  have h₂ : (k:ℝ) ≤ 4 := by exact_mod_cast hk.2
  exact ⟨by positivity,le_mul_of_one_le_left (by positivity) h₁,by nlinarith⟩


end FoldManifolds
