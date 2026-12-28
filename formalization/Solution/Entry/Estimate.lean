module
public import Solution.Entry.Displacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank independent derivative estimate on the entrance section
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}

def entranceCost (p : Data) (l : ℕ) (b C R : ℝ) :=
  earlyCost p l b C + (2*highConstant p+2*rootCurvature p R) + 1

theorem RootStability.entranceCost_pos (h : RootStability p δ R)
    (hf : CutDomain p l K b C) : 0 < entranceCost p l b C R := by
  have := h.earlyCost_pos hf
  have := h.high_pos
  have := h.curvature
  unfold entranceCost; positivity

namespace RecoveryPlan
variable (q : RecoveryPlan p l n K b C M e H N E₀ δ S)
include q

theorem entry_formula (hw : ‖w‖ < 2*p.r) (he : e ≤ 1) (v : W) :
    fderiv ℝ (entryError p n (S.crit n) (S.m e n)) w v =
      fderiv ℝ (fun z => started p n e (S.m e n) z 0) w v -
      slowAxis (activeLow p n e v) -
      ptFast (fderiv ℝ (baseLift p n (S.crit n)) w v) +
      fderiv ℝ (remainder p n e (S.m e n) (J p e)) (par 0 w) (par 0 v) := by
  have ht : 0 ∈ stepInterval p e := ⟨(past_bounds p q.force.order e).2.le,
    div_nonneg (mul_nonneg (by norm_num) q.force.entry.le) q.chain.parameter.1.le⟩
  have hf := (q.force.differentiable q.chain.parameter he (q.seed.near hw)
    (q.seed.initial q.entrance hw) ht).1.hasFDerivAt
  have hb := ((baseLift_smooth q.entrance hw).differentiableAt one_ne_zero).hasFDerivAt
  have hm := ((q.remainder_smooth (q.entrance_mem hw) (J p e)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hd := ((hf.sub (slowAxis.comp (activeLow p n e)).hasFDerivAt).sub
    (ptFast.hasFDerivAt.comp w hb)).add (hm.comp w parLabel.hasFDerivAt)
  have heq := hd.congr_of_eventuallyEq (f₁ := entryError p n (S.crit n) (S.m e n))
    (by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with z hz
      exact q.entry_error hz)
  exact congrArg (fun A : W →L[ℝ] E => A v) heq.fderiv

theorem entry_derivative {d : ℝ} (h : RootStability p d R)
    (hw : ‖w‖ < p.r) (he : e ≤ 1) (he' : e ≤ p.r) (hj : (J p e:ℝ)⁻¹ ≤ e^2)
    (ht : tailJetCost p l b C M H N E₀ * logLoss p (J p e) ≤ e^10) :
    ‖fderiv ℝ (entryError p n (S.crit n) (S.m e n)) w‖ ≤ entranceCost p l b C R * e := by
  have hp := q.chain.parameter.1
  have hw' : ‖w‖ < 2*p.r := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (h.entranceCost_pos q.force.toCutDomain).le hp.le)
  intro v
  have h₁ := q.root.early_derivative q.force q.chain.parameter he q.entrance q.seed hw' v
    (hj.trans (pow_le_of_le_one hp.le he (by decide : 2 ≠ 0)))
  have h₂ := h.active_error q.entrance hw hp he' hj (S.A e) v
  have h₃ := q.remainder_label (q.entrance_mem hw') (i := p.h) ⟨by linarith [q.force.order],le_rfl⟩
    (m := J p e) le_rfl v
  rw [obs_self,lower_self,norm_ext] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right (ht.trans
    (pow_le_of_le_one hp.le he (by decide : 10 ≠ 0))) (norm_nonneg _))
  rw [q.entry_formula hw' he,entranceCost,add_mul,add_mul,one_mul,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₄)
  rw [← sub_add_cancel (fderiv ℝ (fun z => started p n e (S.m e n) z 0) w v)
    (fderiv ℝ (activeSeed p n e (S.A e) (S.crit n)) w v),add_sub_assoc,add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end RecoveryPlan


end FoldManifolds

