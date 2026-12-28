module
public import Solution.History.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating the nonlinear fixed point with one loss of weight
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {Y L σ M B : ℝ} {S : Set D} {x z : D} {k : ℕ}
  {F : Phase × D → Phase} {u : D → History}

def pastDerivative (u : D → History) (x : D) (t : ℝ) :=
  fderiv ℝ (fun z => u z t) x

namespace SmoothPast
variable (h : SmoothPast p Y L σ M S F) (hu : SolvesPast p Y σ S F u)
include h hu

theorem op_bound (hx : x ∈ S) : HistBound 0 M (traceOp F u x) :=
  ⟨h.jets.derivative.cont.comp_continuous (hu.trace_cont hx) (hu.trace_mem hx),h.jets.nn,
    fun t => by simpa [historyWeight] using! h.jets.derivative.norm_le (hu.trace_mem hx t)⟩

theorem left_bound (hx : x ∈ S) : HistBound 0 L (leftOp F u x) := by
  refine ⟨(h.op_bound hu hx).cont.clm_comp continuous_const,h.lip.1,fun t => ?_⟩
  simpa [historyWeight] using! h.small _ (hu.trace_mem hx t)

theorem right_bound (hx : x ∈ S) (d : D) :
    HistBound σ (M*‖d‖) (fun t => rightOp F u x t d) := by
  have hb := (h.op_bound hu hx).apply (HistBound.const h.range.pos.le
    ((ContinuousLinearMap.inr ℝ Phase D) d))
  rw [zero_add,ContinuousLinearMap.inr_apply,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    at hb
  exact hb

theorem nonlinear_remainder (hx : x ∈ S) (hz : z ∈ S) :
    HistBound (σ+σ) (M*(linearCost σ L 1 M+1)^2*‖z-x‖^2)
      (F ∘ fullTrace u z - F ∘ fullTrace u x -
        fun t => traceOp F u x t ((fullTrace u z - fullTrace u x) t)) := by
  have ht := h.trace_difference hu hx hz
  have hn := h.jets.nn
  refine ⟨((h.as_equation hu hz).rhs.cont.sub (h.as_equation hu hx).rhs.cont).sub
    ((h.op_bound hu hx).cont.clm_apply ht.cont),by positivity,fun t => ?_⟩
  refine (h.jets.remainder h.domain (hu.trace_mem hx t) (hu.trace_mem hz t)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ht.bound t) 2) hn).trans_eq ?_)
  rw [historyWeight_add]; ring

theorem derivative (hx : x ∈ S) :
    (∀ t, HasFDerivAt (fun z => u z t) (pastDerivative u x t) x) ∧
    ∀ d, Variation p σ (leftOp F u x) (initialMean d) (fun t => rightOp F u x t d)
      (fun t => pastDerivative u x t d) := by
  have hl := h.left_bound hu hx
  obtain ⟨T,hT⟩ := variation_linear h.range.toWeightGap h.lip.2 hl initialMean_bound
    (G := rightOp F u x) (h.right_bound hu hx)
  have hr (z) (hz : z ∈ S) :
      HistBound (σ+σ) (linearCost σ L 0 (M*(linearCost σ L 1 M+1)^2)*‖z-x‖^2)
        (u z-u x-fun t => T t (z-x)) := by
    have ht := (h.as_equation hu hz).sub h.range.alpha_lt (h.as_equation hu hx)
    have he := (ht.sub h.range.alpha_lt (hT (z-x))).mono (le_add_of_nonneg_right h.range.pos.le)
    rw [← map_sub,sub_self] at he
    rw [← linearCost_mul,zero_mul]
    apply he.estimate h.range.step h.lip.2 norm_zero.le hl
    convert h.nonlinear_remainder hu hx hz using 1
    ext1 t
    have hi : fullTrace u z t - fullTrace u x t =
        (ContinuousLinearMap.inl ℝ Phase D) (u z t-u x t) +
        (ContinuousLinearMap.inr ℝ Phase D) (z-x) := by
      change (u z t-u x t,z-x) = (u z t-u x t,0) + (0,z-x)
      simp
    simp only [Pi.sub_apply]
    rw [hi,map_add]
    simp only [leftOp,rightOp,histApply,Pi.sub_apply,Pi.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  have heq (t) : pastDerivative u x t = T t := (history_derivative h.open_set hx hr t).fderiv
  refine ⟨fun t => by rw [heq]; exact history_derivative h.open_set hx hr t,fun d => ?_⟩
  simp_rw [heq]
  exact hT d

end SmoothPast

end FoldManifolds
