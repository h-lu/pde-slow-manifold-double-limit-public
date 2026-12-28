module
public import Solution.History.Nonlinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translation of the complete history and its invariant graph
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {a s t Y L σ α M : ℝ} {F : Phase → Phase} {u : History}

def shiftedPast (u : History) (s t : ℝ) := u (min t 0+s)

theorem HistBound.shifted (hu : HistBound α M u) (hs : s ≤ 0) :
    HistBound α (M*historyWeight α s) (shiftedPast u s) := by
  refine ⟨hu.cont.comp ((continuous_id'.min continuous_const).add continuous_const),
    mul_nonneg hu.nonneg (historyWeight_pos _ _).le,fun t => ?_⟩
  have h : min t 0+s ≤ 0 := add_nonpos (min_le_right _ _) hs
  refine (hu.bound _).trans_eq ?_
  rw [historyWeight,min_eq_left h,historyWeight,historyWeight,min_eq_left hs,
    mul_add,Real.exp_add]; ring

theorem PastSolution.mean (h : PastSolution p Y σ a F u) (t : ℝ) :
    (u t).1 = a + ∫ r in (0:ℝ)..min t 0, (F (u r)).1 :=
  congrArg (fun w : History => (w t).1) h.eqn.symm

theorem PastSolution.mean_zero (h : PastSolution p Y σ a F u) : (u 0).1 = a := by
  rw [h.mean 0,min_self,intervalIntegral.integral_same,add_zero]

theorem PastSolution.high (h : PastSolution p Y σ a F u) (t : ℝ) :
    (u t).2 = pastHigh p (fun r => (F (u r)).2) t := by
  have hh := congrArg (fun w : History => (w t).2) h.eqn.symm
  exact hh.trans (zero_add _)

theorem PastSolution.shift (h : PastSolution p Y σ a F u) (hf : HistForce p Y L σ F)
    (hs : s ≤ 0) : PastSolution p Y σ (u s).1 F (shiftedPast u s) := by
  have hc := (hf.forcing h.growth.cont h.stays).fst.cont
  refine ⟨⟨_,h.growth.choose_spec.shifted hs⟩,fun t => h.stays _,?_⟩
  funext t
  have ht := min_le_right t 0
  have hst := add_nonpos ht hs
  apply Prod.ext
  · change (u s).1 + (∫ r in (0:ℝ)..min t 0, (F (u (min r 0+s))).1) = (u (min t 0+s)).1
    have he : (∫ r in (0:ℝ)..min t 0, (F (u (min r 0+s))).1) =
        ∫ r in (0:ℝ)..min t 0, (F (u (r+s))).1 := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_ge ht] at hr
      simp only [min_eq_left hr.2]
    rw [he,intervalIntegral.integral_comp_add_right (fun r => (F (u r)).1) s,zero_add,
      h.mean s,h.mean (min t 0+s),min_eq_left hs,min_eq_left hst,add_assoc]
    exact congrArg (a+·) (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _))
  · change (0:X) + pastHigh p (fun r => (F (shiftedPast u s r)).2) t = (u (min t 0+s)).2
    rw [zero_add,h.high]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have h₀ : min t 0-r ≤ 0 := sub_nonpos.mpr (ht.trans (mem_Ioi.mp hr).le)
    simp only [pastIntegrand,shiftedPast,min_eq_left h₀,min_eq_left hst,
      show min t 0-r+s = min t 0+s-r by ring]

def pastOrbit (p : Data) (Y σ a : ℝ) (F : Phase → Phase) : History :=
  Classical.epsilon (PastSolution p Y σ a F)

def pastGraph (p : Data) (Y σ : ℝ) (F : Phase → Phase) (a : ℝ) :=
  (pastOrbit p Y σ a F 0).2

theorem HistForce.orbit (h : HistForce p Y L σ F) (a : ℝ) :
    PastSolution p Y σ a F (pastOrbit p Y σ a F) := Classical.epsilon_spec (h.exists_solution _)

theorem PastSolution.on_graph (h : PastSolution p Y σ a F u) (hf : HistForce p Y L σ F)
    (ht : t ≤ 0) : (u t).2 = pastGraph p Y σ F (u t).1 := by
  have hu := hf.unique (h.shift hf ht) (hf.orbit _)
  simpa only [shiftedPast,min_self,zero_add,pastGraph] using
    (congrArg (fun w : History => (w 0).2) hu)


end FoldManifolds
