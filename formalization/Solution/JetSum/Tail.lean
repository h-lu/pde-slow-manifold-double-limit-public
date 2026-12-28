module
public import Solution.JetSum.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The three inequalities and ambient differentiability in TailBounds
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}

namespace JetPlan
variable (q : JetPlan p l n K b C M e H N E₀ S)
include q

theorem remainder_value (hx : x ∈ wideSet p e) (hm : J p e ≤ m) (hi : i ∈ Icc (-p.h) p.h) :
    ‖obs p i (remainder p n e (S.m e n) m x)‖ ≤
      N^6*sumLoss p * (m:ℝ)^(i-p.h-deltaH p) * ‖activeHigh p n e x‖ := by
  let v := activeHigh p n e x
  let Y := fun j => readStep n (S.m e n) j x
  let Z := started p n e (S.m e n) x.snd
  have hm' := (J_pos p e).trans_le hm
  have hc := q.chain.centered_series q.force.toCutDomain q.wide hx
  have ht := atObservation_tail hm' (hc.summable q.force.order) Z
  change ‖obs p i (FoldManifolds.base n (S.m e n).ψ x - meanPath p e x.fst -
    partialPath Z Y m x.fst - pt 0 (v - P m v))‖ ≤ _
  rw [q.wide.sum x hx,add_sub_cancel_left,ht]
  exact hc.tail q.force.order q.force.length (by positivity) hm' hi

theorem remainder_smooth (hx : x ∈ jetDomain p e) (m : ℕ) :
    ContDiffAt ℝ 1 (remainder p n e (S.m e n) m) x := by
  obtain ⟨F,hF⟩ := q.wide.jets q.base.smooth q.force q.chain
  rw [remainder_formula]
  exact (q.smooth.1 _ hx).sub (hF.centered_smooth hx.1 m)

theorem remainder_derivative (hx : x ∈ jetDomain p e) (hi : i ∈ Icc (-p.h) p.h)
    (hc : ClockBudget p l b C e x.fst L) (hm : J p e ≤ m) (u : D) :
    ‖obs p i (fderiv ℝ (remainder p n e (S.m e n) m) x u)‖ ≤
      tailJetCost p l b C M H N E₀ * directionNorm p i L u * logLoss p m := by
  obtain ⟨F,hF⟩ := q.wide.jets q.base.smooth q.force q.chain
  obtain ⟨hs,ht⟩ := q.smooth
  rw [remainder_formula,fderiv_sub ((hs _ hx).differentiableAt one_ne_zero)
    ((hF.centered_smooth hx.1 m).differentiableAt one_ne_zero),sub_apply]
  have ha : Continuous (fun A : D →L[ℝ] E => A u) := continuous_id'.clm_apply continuous_const
  have hu := ((ha.tendsto _).comp (ht.tendsto_at hx)).sub_const
    (fderiv ℝ (centeredPrefix p n e (S.m e n) m) x u)
  refine le_of_tendsto (((obs_continuous hi.2).tendsto _).comp hu).norm ?_
  filter_upwards [eventually_ge_atTop m] with r hr
  exact q.block hx hi hc hm hr u

theorem remainder_label (hx : x ∈ jetDomain p e) (hi : i ∈ Icc (-p.h) p.h)
    (hm : J p e ≤ m) (v : W) :
    ‖obs p i (fderiv ℝ (remainder p n e (S.m e n) m) x (par 0 v))‖ ≤
      tailJetCost p l b C M H N E₀ * logLoss p m * ‖lower p i (ext v)‖ := by
  simpa only [directionNorm,par_fst,par_snd,abs_zero,mul_zero,zero_add,mul_right_comm
    (tailJetCost p l b C M H N E₀) ‖lower p i (ext v)‖] using
    q.remainder_derivative hx hi (q.all_time hx) hm (par 0 v)

theorem remainder_time (hx : x ∈ jetDomain p e) (hj : 2 ≤ J p e)
    (hτ : 1 ≤ x.fst) (hm : J p e ≤ m) :
    ‖fderiv ℝ (remainder p n e (S.m e n) m) x (par 1 0)‖ ≤
      tailJetCost p l b C M H N E₀ * lateTimeCost p l b C e * logLoss p m := by
  have hc := lateTime_budget q.force.toCutDomain q.chain.parameter.1 hj hτ
  have hu := q.remainder_derivative hx q.hh hc hm (par 1 0)
  simpa only [obs_self,directionNorm,par_fst,par_snd,abs_one,mul_one,ext_zero,lower_self,
    norm_zero,add_zero] using hu

theorem tail (hj : 2 ≤ J p e)
    (hV : N^6*sumLoss p ≤ R)
    (hD : tailJetCost p l b C M H N E₀ * lateTimeCost p l b C e ≤ R) :
    TailBounds p n e R (S.m e n) := by
  intro x hx m hm g A d
  have he := q.chain.parameter.1
  have hd := jetDomain_mem q.force.order q.force.entry he
    (show x ∈ timeBox 0 (horizon p e) (2*p.r) from ⟨hx.1,hx.2.2⟩)
  have hl := logLoss_pos p ((J_pos p e).trans_le hm)
  have hc := (lateTime_budget q.force.toCutDomain he hj (le_refl (1:ℝ))).one
  refine ⟨q.remainder_smooth hd m,fun hτ => (q.remainder_time hd hj hτ hm).trans ?_,
    fun i hi => ⟨?_,fun v => (q.remainder_label hd hi hm v).trans ?_⟩⟩
  · unfold d
    rw [mul_assoc R]
    exact mul_le_mul_of_nonneg_right hD hl.le
  · have hv := q.remainder_value hd.1 hm hi
    rw [activeHigh_apply,hx.2.1] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hV (by positivity)) (norm_nonneg _))
  · unfold d
    rw [mul_assoc R]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right q.price_nn hc).trans hD) hl.le) (norm_nonneg _)

end JetPlan

end FoldManifolds
