module
public import Solution.Damping.Cross
public import Solution.Entry.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The low-label trajectory and the error of the fixed-label section
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T h : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ U c₀ : ℝ}

def lead (p : Data) (n : ℕ) (e : ℝ) (m : Frame) (w : W) : Path :=
  started p n e m w + meanPath p e

def meanTail (p : Data) (n : ℕ) (e : ℝ) (m : Frame) (w : W) (t : ℝ) :=
  aMean (remainder p n e m (J p e) (par t w))

namespace RecoveryPlan
variable (q : RecoveryPlan p l n K b C M e H N E₀ δ S)
include q

theorem epos : 0 < e := q.chain.parameter.1

theorem horizon_pos : 0 < horizon p e := by
  have := q.epos
  have := q.force.entry
  unfold horizon; positivity

theorem point (ht : t ∈ Icc 0 (horizon p e)) (hw : ‖w‖ < 2*p.r) :
    par t w ∈ jetDomain p e :=
  jetDomain_mem q.force.order q.force.entry q.epos ⟨ht,hw⟩

theorem lead_extended (hw : ‖w‖ < 2*p.r) :
    Extended p n e 0 (horizon p e) (lead p n e (S.m e n) w - meanPath p e) := by
  rw [lead,add_sub_cancel_right]
  exact (q.seed.lift hw).1.restrict (past_bounds p q.force.order e).2.le q.horizon_pos.le
    (wide_step (q.point (right_mem_Icc.mpr q.horizon_pos.le) hw).1).2

theorem identity (ht : t ∈ Icc 0 (horizon p e)) (hw : w ∈ ballN n (2*p.r)) :
    (S.m e n).ψ (par t w) =
      lead p n e (S.m e n) w t + remainder p n e (S.m e n) (J p e) (par t w) +
      slowAxis (w-activeLow p n e w) := by
  rw [← lift_active (S.m e n).ψ (x := par t w) hw.1,q.wide.lift_start (q.point ht hw.2).1]
  rw [par_fst,par_snd,lead,Pi.add_apply]
  change started p n e (S.m e n) w t + _ + _ + _ = _
  abel

theorem means (ht : t ∈ Icc 0 (horizon p e)) (hw : w ∈ ballN n (2*p.r)) :
    chartMean (S.m e n).ψ w t = aMean (lead p n e (S.m e n) w t) +
      meanTail p n e (S.m e n) w t := by
  rw [chartMean,q.identity ht hw]
  change aMeanCL (_ + _ + _) = _
  rw [map_add,map_add,show aMeanCL (slowAxis (w-activeLow p n e w)) = 0 by
    change (0:X) 0 = 0; rfl,add_zero]
  rfl

theorem zero_tail (ht : t ∈ Icc 0 (horizon p e)) :
    remainder p n e (S.m e n) (J p e) (par t 0) = 0 := by
  have hh := q.remainder_value (q.point ht
    (show ‖(0:W)‖ < 2*p.r by rw [norm_zero]; linarith [q.root.radius])).1 le_rfl q.hh
  rw [obs_self,activeHigh_apply,par_snd,clip_zero,high,low,clip_zero,sub_zero,ext_zero,
    norm_zero,mul_zero] at hh
  exact norm_le_zero_iff.mp hh

theorem distance (ht : t ∈ Icc 0 (horizon p e)) (hw : w ∈ ballN n (2*p.r)) :
    ‖(S.m e n).ψ (par t w) - lead p n e (S.m e n) w t‖ ≤ 3 * ‖w‖ := by
  have hr := q.tail_label_lip le_rfl (q.point ht hw.2)
    (q.point ht (show ‖(0:W)‖ < 2*p.r by rw [norm_zero]; linarith [q.root.radius])) rfl
  rw [q.zero_tail ht,sub_zero,par_snd,par_snd,sub_zero] at hr
  rw [q.identity ht hw,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add (d := ‖w‖ + ‖w‖)
    (hr.trans (mul_le_mul_of_nonneg_right q.tiny (norm_nonneg _))) ?_ |>.trans ?_)
  · rw [slowAxis_norm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (activeLow_norm p n e w))
  · linarith [norm_nonneg w]

end RecoveryPlan

end FoldManifolds
