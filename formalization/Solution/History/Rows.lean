module
public import Solution.History.Shift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row identities at the infinite lower endpoint
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {α M t r : ℝ} {f : ℝ → X}

theorem pastHigh_row (ha : α < μ p 1) (hf : HistBound α M f)
    (ht : t ≤ 0) (j : ℕ) :
    pastHigh p f t j = ∫ s in Ioi (0:ℝ), Real.exp (-μ p j*s)*Q (f (t-s)) j := by
  have hi := pastHigh_integrable ha hf t
  have he : pastHigh p f t j = ∫ s in Ioi (0:ℝ), (coeffCL j) (pastIntegrand p f t s) :=
    ((coeffCL j).integral_comp_comm hi).symm
  rw [he]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  change heatQ p s (f (min t 0-s)) j = _
  rw [min_eq_left ht,heatQ_coord _ (mem_Ioi.mp hs).le]

theorem pastHigh_zero (ha : α < μ p 1) (hf : HistBound α M f)
    (ht : t ≤ 0) : pastHigh p f t 0 = 0 := by
  simp [pastHigh_row ha hf ht,Q_apply]

theorem pastHigh_limit (ha : α < μ p 1) (hf : HistBound α M f) (ht : t ≤ 0) (j : ℕ) :
    Tendsto (fun l => ∫ r in l..t, Real.exp (μ p j*r) * Q (f r) j)
      atBot (𝓝 (Real.exp (μ p j*t)*pastHigh p f t j)) := by
  have hi := ((coeffCL j).integrable_comp (pastHigh_integrable ha hf t))
  have hu : Tendsto (fun l : ℝ => t-l) atBot atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop
  have hh := (intervalIntegral_tendsto_integral_Ioi 0 hi hu).const_mul (Real.exp (μ p j*t))
  rw [(coeffCL j).integral_comp_comm (pastHigh_integrable ha hf t)] at hh
  apply hh.congr'
  filter_upwards [eventually_le_atBot t] with l hl
  have he := intervalIntegral.integral_comp_sub_left
    (a := 0) (b := t-l) (fun r => Real.exp (μ p j*r) * Q (f r) j) t
  rw [sub_sub_cancel,sub_zero] at he
  rw [← he,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (sub_nonneg.mpr hl)] at hs
  change Real.exp (μ p j*t)*heatQ p s (f (min t 0-s)) j =
    Real.exp (μ p j*(t-s))*Q (f (t-s)) j
  rw [min_eq_left ht,heatQ_coord _ hs.1,← mul_assoc,← Real.exp_add,
    show μ p j*t + -μ p j*s = μ p j*(t-s) by ring]

theorem pastHigh_transfer (ha : α < μ p 1) (hf : HistBound α M f)
    (hr : r ≤ 0) (ht : t ≤ 0) (j : ℕ) :
    Real.exp (μ p j*t)*pastHigh p f t j = Real.exp (μ p j*r)*pastHigh p f r j +
      ∫ s in r..t, Real.exp (μ p j*s) * Q (f s) j := by
  have hc : Continuous (fun s => Real.exp (μ p j*s) * Q (f s) j) :=
    (continuous_const.mul continuous_id').rexp.mul
      ((coeffCL j).continuous.comp (removeCL.continuous.comp hf.cont))
  exact tendsto_nhds_unique (pastHigh_limit ha hf ht j)
    (((pastHigh_limit ha hf hr j).add_const _).congr fun l =>
      intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _))


end FoldManifolds

