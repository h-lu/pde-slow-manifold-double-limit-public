module
public import Solution.History.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear Lyapunov–Perron equation with an invariant fluctuation ball
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {a t Y L σ α M N : ℝ} {F G : Phase → Phase} {u v : History}

def fluctuationSlab (Y : ℝ) : Set Phase := {x | ‖x.2‖ ≤ Y}

theorem closed_fluctuationSlab (Y : ℝ) : IsClosed (fluctuationSlab Y) :=
  isClosed_le continuous_snd.norm continuous_const

structure HistForce (p : Data) (Y L σ : ℝ) (F : Phase → Phase) : Prop where
  radius : 0 ≤ Y
  lip : L ∈ Ico 0 σ
  gap : WeightGap p σ σ
  cont : ContinuousOn F (fluctuationSlab Y)
  size : ∃ N ≥ 0, ∀ x ∈ fluctuationSlab Y, ‖F x‖ ≤ N
  high : ∀ x ∈ fluctuationSlab Y, ‖(F x).2‖ ≤ μ p 1 * Y
  bound : ∀ x ∈ fluctuationSlab Y, ∀ y ∈ fluctuationSlab Y, ‖F x-F y‖ ≤ L*‖x-y‖

def pastMap (p : Data) (a : ℝ) (F : Phase → Phase) (u : History) : History :=
  (fun _ => (a,0)) + historyIntegral p (F ∘ u)

structure PastSolution (p : Data) (Y σ a : ℝ) (F : Phase → Phase) (u : History) : Prop where
  growth : HasGrowth σ u
  stays : Stays (fluctuationSlab Y) u
  eqn : pastMap p a F u = u

theorem HasGrowth.cont {u : History} (h : HasGrowth α u) : Continuous u :=
  h.choose_spec.cont

theorem HasGrowth.mono (h : HasGrowth α u) {β : ℝ} (ha : α ≤ β) : HasGrowth β u :=
  ⟨_,h.choose_spec.mono ha le_rfl⟩

namespace HistForce

variable (h : HistForce p Y L σ F)
include h

theorem ratio : L/σ ∈ Ico 0 1 :=
  ⟨div_nonneg h.lip.1 h.gap.pos.le,(div_lt_one h.gap.pos).2 h.lip.2⟩

theorem forcing (hc : Continuous u) (hu : Stays (fluctuationSlab Y) u) :
    HistBound 0 (Classical.choose h.size) (F ∘ u) := by
  have hb := Classical.choose_spec h.size
  exact ⟨h.cont.comp_continuous hc hu,hb.1,fun t => by
    simpa only [historyWeight,neg_zero,zero_mul,Real.exp_zero,mul_one,Function.comp_apply] using hb.2 _ (hu t)⟩

theorem maps (a : ℝ) (hu : HasGrowth σ u) (hs : Stays (fluctuationSlab Y) u) :
    HasGrowth σ (pastMap p a F u) ∧ Stays (fluctuationSlab Y) (pastMap p a F u) := by
  have hf := h.forcing hu.cont hs
  refine ⟨⟨_,(HistBound.const h.gap.pos.le (a,(0:X))).add
    (h.gap.integral_bound (hf.mono h.gap.pos.le le_rfl))⟩,?_⟩
  have hm := h.gap.pos.trans h.gap.alpha_lt
  have hg : HistBound 0 (μ p 1 * Y) (fun r => (F (u r)).2) :=
    ⟨hf.cont.snd,mul_nonneg hm.le h.radius,fun t => by
      simpa only [historyWeight,neg_zero,zero_mul,Real.exp_zero,mul_one] using h.high _ (hs t)⟩
  intro t
  change ‖(0:X) + pastHigh p (fun r => (F (u r)).2) t‖ ≤ Y
  rw [zero_add]
  simpa only [historyWeight,neg_zero,zero_mul,Real.exp_zero,mul_one,sub_zero,
    mul_div_cancel_left₀ _ hm.ne'] using pastHigh_norm hm hg t

theorem difference (a : ℝ) (hw : WeightGap p σ α)
    (hu : Continuous u) (hs : Stays (fluctuationSlab Y) u)
    (hv : Continuous v) (ht : Stays (fluctuationSlab Y) v)
    (hd : HistBound α M (u-v)) :
    HistBound α (L/σ*M) (pastMap p a F u - pastMap p a F v) := by
  have hf := (h.forcing hu hs).mono hw.alpha_pos.le le_rfl
  have hg := (h.forcing hv ht).mono hw.alpha_pos.le le_rfl
  rw [pastMap,pastMap,add_sub_add_left_eq_sub,← historyIntegral_sub hw.alpha_lt hf hg,
    div_mul_eq_mul_div]
  refine hw.integral_bound ⟨hf.cont.sub hg.cont,mul_nonneg h.lip.1 hd.nonneg,fun t => ?_⟩
  rw [mul_assoc]
  exact (h.bound _ (hs t) _ (ht t)).trans (mul_le_mul_of_nonneg_left (hd.bound _) h.lip.1)

theorem exists_solution (a : ℝ) : ∃ u, PastSolution p Y σ a F u := by
  have hz : (0:Phase) ∈ fluctuationSlab Y := by change ‖(0:X)‖ ≤ Y; rw [norm_zero]; exact h.radius
  obtain ⟨u,hu,hs,he⟩ := history_fixed (closed_fluctuationSlab Y) hz h.ratio (fun _ => h.maps a)
    (fun _ _ hu hs hv ht _ => h.difference a h.gap hu.cont hs hv.cont ht)
  exact ⟨u,hu,hs,he⟩

theorem unique (hu : PastSolution p Y σ a F u) (hv : PastSolution p Y σ a F v) : u = v := by
  refine history_unique hu.growth hv.growth h.ratio.2 fun M hd => ?_
  have he := h.difference a h.gap hu.growth.cont hu.stays hv.growth.cont hv.stays hd
  rwa [hu.eqn,hv.eqn] at he

end HistForce


end FoldManifolds
