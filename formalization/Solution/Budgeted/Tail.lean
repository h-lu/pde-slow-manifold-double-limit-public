module
public import Solution.Budgeted.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiability of the remainders on finite trials at fixed B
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

namespace BandPlan
variable (q : BandPlan p l n K b C M e H N E₀ S)
include q

theorem remainder_value (hx : x ∈ wideSet p e) (hm : J p e ≤ m) (hi : i ∈ Icc (-p.h) p.h) :
    ‖obs p i (remainder p n e (S.m e n) m x)‖ ≤
      N^6*sumLoss p * (m:ℝ)^(i-p.h-deltaH p) * ‖activeHigh p n e x‖ := by
  let v := activeHigh p n e x
  let Y := fun j => readStep n (S.m e n) j x
  let Z := started p n e (S.m e n) x.snd
  have hm' := (J_pos p e).trans_le hm
  have hc := q.chain.centered_series q.wide hx
  have ht := atObservation_tail hm' (hc.summable q.force.order) Z
  change ‖obs p i (FoldManifolds.base n (S.m e n).ψ x - meanPath p e x.fst -
    partialPath Z Y m x.fst - pt 0 (v - P m v))‖ ≤ _
  rw [q.wide.sum x hx,add_sub_cancel_left,ht]
  exact hc.tail q.force.order q.force.length (by positivity) hm' hi

theorem remainder_smooth (hx : x ∈ jetDomain p e) (m : ℕ) :
    ContDiffAt ℝ 1 (remainder p n e (S.m e n) m) x := by
  obtain ⟨F,hF⟩ := q.wide.band_jets q.base.smooth q.force q.chain
  rw [remainder_formula]
  exact (q.smooth.1 _ hx).sub (hF.centered_smooth hx.1 m)

theorem remainder_derivative (hx : x ∈ jetDomain p e) (hi : i ∈ Icc (-p.h) p.h)
    (hc : ClockBudget p l b C e x.fst L) (hm : J p e ≤ m) (u : D) :
    ‖obs p i (fderiv ℝ (remainder p n e (S.m e n) m) x u)‖ ≤
      bandTail p l b C M H N E₀ * directionNorm p i L u * logLoss p m := by
  obtain ⟨F,hF⟩ := q.wide.band_jets q.base.smooth q.force q.chain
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
      bandTail p l b C M H N E₀ * logLoss p m * ‖lower p i (ext v)‖ := by
  simpa only [directionNorm,par_fst,par_snd,abs_zero,mul_zero,zero_add,mul_right_comm
    (bandTail p l b C M H N E₀) ‖lower p i (ext v)‖] using
    q.remainder_derivative hx hi (q.all_time hx) hm (par 0 v)

theorem remainder_time (hx : x ∈ jetDomain p e) (hj : 2 ≤ J p e)
    (hτ : 1 ≤ x.fst) (hm : J p e ≤ m) :
    ‖fderiv ℝ (remainder p n e (S.m e n) m) x (par 1 0)‖ ≤
      bandTail p l b C M H N E₀ * lateTimeCost p l b C e * logLoss p m := by
  have hc := lateTime_budget q.force.toCutDomain q.chain.parameter.1 hj hτ
  have hu := q.remainder_derivative hx q.hh hc hm (par 1 0)
  simpa only [obs_self,directionNorm,par_fst,par_snd,abs_one,mul_one,ext_zero,lower_self,
    norm_zero,add_zero] using hu

end BandPlan

end FoldManifolds

