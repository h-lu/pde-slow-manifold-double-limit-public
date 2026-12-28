module
public import Solution.History.Semigroup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence and continuity of the integral from the infinite past
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {t r α β M N : ℝ} {f : ℝ → X}

/-- Weighted growth measured on the whole line, with the weight kept constant after time zero. -/
structure HistBound {Y : Type} [NormedAddCommGroup Y] (α M : ℝ) (u : ℝ → Y) : Prop where
  cont : Continuous u
  nonneg : 0 ≤ M
  bound : ∀ t, ‖u t‖ ≤ M * historyWeight α t

def pastIntegrand (p : Data) (f : ℝ → X) (t r : ℝ) :=
  heatQ p r (f (min t 0 - r))

def pastHigh (p : Data) (f : ℝ → X) (t : ℝ) :=
  ∫ r in Ioi (0:ℝ), pastIntegrand p f t r

theorem pastIntegrand_cont (p : Data) (hf : Continuous f) :
    Continuous (fun v : ℝ × ℝ => pastIntegrand p f v.1 v.2) :=
  (heatQ_continuous p).comp (f := fun v : ℝ × ℝ => (v.2,f (min v.1 0 - v.2)))
    (continuous_snd.prodMk (hf.comp ((continuous_fst.min continuous_const).sub continuous_snd)))

theorem pastIntegrand_bound (p : Data) (hf : HistBound α M f) (t : ℝ) (hr : 0 ≤ r) :
    ‖pastIntegrand p f t r‖ ≤ M * historyWeight α t * Real.exp ((α-μ p 1)*r) := by
  refine (heatQ_norm p hr _).trans ((mul_le_mul_of_nonneg_left (hf.bound _)
    (Real.exp_pos _).le).trans_eq ?_)
  rw [historyWeight_back _ _ hr,sub_mul,Real.exp_sub,neg_mul,Real.exp_neg]
  ring

theorem pastHigh_integrable (ha : α < μ p 1) (hf : HistBound α M f) (t : ℝ) :
    IntegrableOn (pastIntegrand p f t) (Ioi 0) volume := by
  have hc := (pastIntegrand_cont p hf.cont).comp (continuous_const.prodMk continuous_id' :
    Continuous (fun r => (t,r)))
  exact ((integrableOn_exp_mul_Ioi (sub_neg.mpr ha) 0).const_mul (M*historyWeight α t)).mono'
    hc.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono
      fun _ hr => pastIntegrand_bound p hf t (mem_Ioi.mp hr).le)

theorem pastHigh_norm (ha : α < μ p 1) (hf : HistBound α M f) (t : ℝ) :
    ‖pastHigh p f t‖ ≤ M / (μ p 1 - α) * historyWeight α t := by
  have hi := (integrableOn_exp_mul_Ioi (sub_neg.mpr ha) 0).const_mul (M*historyWeight α t)
  refine (norm_integral_le_of_norm_le hi ((ae_restrict_mem measurableSet_Ioi).mono
    fun _ hr => pastIntegrand_bound p hf t (mem_Ioi.mp hr).le)).trans_eq ?_
  rw [integral_const_mul,integral_exp_mul_Ioi (sub_neg.mpr ha),mul_zero,Real.exp_zero,
    ← neg_sub (μ p 1),neg_div_neg_eq]
  ring

theorem pastHigh_cont (ha : α < μ p 1) (hf : HistBound α M f) :
    Continuous (pastHigh p f) := by
  have hc := pastIntegrand_cont p hf.cont
  apply continuous_iff_continuousAt.mpr
  intro t
  have hm : ∀ᶠ s in 𝓝 t, historyWeight α s < historyWeight α t + 1 :=
    (historyWeight_continuous α).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine continuousAt_of_dominated
    (Eventually.of_forall fun s => (pastHigh_integrable ha hf s).aestronglyMeasurable) ?_
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr ha) 0).const_mul (M*(historyWeight α t+1))) ?_
  · filter_upwards [hm] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (pastIntegrand_bound p hf s (mem_Ioi.mp hr).le).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs.le hf.nonneg) (Real.exp_pos _).le)
  · exact Eventually.of_forall fun r =>
      (hc.comp (continuous_id'.prodMk (continuous_const (y := r)))).continuousAt


end FoldManifolds

