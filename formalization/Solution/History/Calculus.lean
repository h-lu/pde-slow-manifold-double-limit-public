module
public import Solution.History.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear history calculus with growth and sup estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {Y : Type} [NormedAddCommGroup Y] {α β M N : ℝ}
  {u v : ℝ → Y} {p : Data} {F G : History}

namespace HistBound

theorem zero (α : ℝ) : HistBound α 0 (0 : ℝ → Y) :=
  ⟨continuous_const,le_rfl,fun t => by simp⟩

theorem const (hα : 0 ≤ α) (y : Y) : HistBound α ‖y‖ (fun _ => y) :=
  ⟨continuous_const,norm_nonneg _,fun t =>
    le_mul_of_one_le_right (norm_nonneg _) (historyWeight_one hα t)⟩

theorem mono (hu : HistBound α M u) (ha : α ≤ β) (hm : M ≤ N) : HistBound β N u :=
  ⟨hu.cont,hu.nonneg.trans hm,fun t => (hu.bound t).trans
    (mul_le_mul hm (historyWeight_mono ha _) (historyWeight_pos _ _).le (hu.nonneg.trans hm))⟩

theorem add (hu : HistBound α M u) (hv : HistBound α N v) : HistBound α (M+N) (u+v) := by
  refine ⟨hu.cont.add hv.cont,add_nonneg hu.nonneg hv.nonneg,fun t => ?_⟩
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hu.bound _) (hv.bound _))

theorem sub (hu : HistBound α M u) (hv : HistBound α N v) : HistBound α (M+N) (u-v) := by
  refine ⟨hu.cont.sub hv.cont,add_nonneg hu.nonneg hv.nonneg,fun t => ?_⟩
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hu.bound _) (hv.bound _))

theorem smul [NormedSpace ℝ Y] (hu : HistBound α M u) (c : ℝ) : HistBound α (|c| * M) (c • u) := by
  refine ⟨continuous_const.smul hu.cont,mul_nonneg (abs_nonneg _) hu.nonneg,fun t => ?_⟩
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.bound t) (abs_nonneg c)

theorem zero_iff (α : ℝ) : HistBound α 0 u ↔ u = 0 := by
  refine ⟨fun h => funext fun t => norm_le_zero_iff.mp (by simpa using h.bound t),
    fun h => h.symm ▸ zero α⟩

end HistBound

theorem historyIntegral_sub (ha : α < μ p 1) (hf : HistBound α M F) (hg : HistBound α N G) :
    historyIntegral p (F-G) = historyIntegral p F - historyIntegral p G := by
  funext t
  apply Prod.ext
  · exact intervalIntegral.integral_sub (hf.fst.cont.intervalIntegrable _ _)
      (hg.fst.cont.intervalIntegrable _ _)
  · change pastHigh p (fun r => (F r).2 - (G r).2) t = _
    simp only [historyIntegral,Pi.sub_apply,Prod.snd_sub,pastHigh,pastIntegrand,heatQ_sub]
    exact integral_sub (pastHigh_integrable ha hf.snd t) (pastHigh_integrable ha hg.snd t)

theorem historyIntegral_smul (p : Data) (c : ℝ) (F : History) :
    historyIntegral p (c • F) = c • historyIntegral p F := by
  funext t
  apply Prod.ext
  · exact intervalIntegral.integral_smul c _
  · simp only [historyIntegral,Pi.smul_apply,Prod.smul_snd,pastHigh,pastIntegrand,heatQ_smul]
    exact integral_smul c _

@[simp] theorem historyIntegral_zero (p : Data) : historyIntegral p 0 = 0 := by
  simpa only [zero_smul] using historyIntegral_smul p 0 0

theorem historyIntegral_add (ha : α < μ p 1) (hf : HistBound α M F) (hg : HistBound α N G) :
    historyIntegral p (F+G) = historyIntegral p F + historyIntegral p G :=
  sub_eq_iff_eq_add.mp (by rw [← historyIntegral_sub ha (hf.add hg) hg,add_sub_cancel_right])


end FoldManifolds
