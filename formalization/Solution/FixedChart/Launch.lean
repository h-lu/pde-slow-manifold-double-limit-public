module
public import Solution.FixedChart.Stop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leading strip and its error in the fixed-section charts
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : FoldManifolds.E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H H₀ T : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ U c₀ : ℝ}
variable {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw} {E C₀ : ℝ}

namespace BandRecovery
variable (q : BandRecovery p l n K b C M e H N E₀ δ S)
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
  have hr := q.tail_label_lip (x := par t w) (y := par t 0) le_rfl ⟨ht,hw.2⟩
    ⟨ht,show ‖(0:W)‖ < 2*p.r by rw [norm_zero]; linarith [q.root.radius]⟩ rfl
  rw [q.zero_tail ht,sub_zero,par_snd,par_snd,sub_zero] at hr
  rw [q.identity ht hw,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add (d := ‖w‖ + ‖w‖)
    (hr.trans (mul_le_mul_of_nonneg_right q.tiny (norm_nonneg _))) ?_ |>.trans ?_)
  · rw [slowAxis_norm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (activeLow_norm p n e w))
  · linarith [norm_nonneg w]

end BandRecovery

namespace BandRecovery
variable (q : BandRecovery p l n K b C M e H N E₀ δ S)
include q

theorem initial_dist (hw : ‖w‖ < 2*p.r) :
    ‖lead p n e (S.m e n) w 0 - lead p n e (S.m e n) 0 0‖ ≤ launchCost p l b C * ‖w‖ := by
  have h₀ : ‖(0:W)‖ < 2*p.r := by rw [norm_zero]; linarith [q.root.radius]
  obtain ⟨hy,hy'⟩ := q.seed.lift hw
  obtain ⟨hz,hz'⟩ := q.seed.lift h₀
  have hi : (0:ℝ) ∈ stepInterval p e :=
    wide_step (q.point (left_mem_Icc.mpr q.horizon_pos.le) hw).1
  have hd := q.force.dependent q.chain.parameter q.hh hy hz hi
  have hs := q.root.activeSeed_lip q.entrance hw h₀ q.hh e (S.A e)
  rw [hy',hz',obs_self,obs_self] at hd
  rw [obs_self,lower_self,sub_zero,norm_ext] at hs
  have hle : forceLip p l b C * (0-past p e) ≤ forceLip p l b C :=
    mul_le_of_le_one_right q.force.lip_nonneg (by linarith [(past_bounds p q.force.order e).1])
  rw [lead,lead,Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub,launchCost,mul_assoc]
  exact hd.trans (mul_le_mul (Real.exp_le_exp.mpr hle) hs (norm_nonneg _) (Real.exp_pos _).le)

theorem launch (hw : ‖w‖ < 2*p.r)
    (hz : (S.m e n).ψ (par 0 0) = pt (flat (ai p e)) (flat p.b))
    (ha : |ai p e - ub p| ≤ a*e) :
    ‖lead p n e (S.m e n) w 0 - rootState p‖ ≤ launchCost p l b C * ‖w‖ + a*e := by
  have ht := left_mem_Icc.mpr q.horizon_pos.le
  have h₀ := zero_mem_ballN n (show 0 < 2*p.r by linarith [q.root.radius])
  rw [q.identity ht h₀,q.zero_tail ht,map_zero,sub_zero,map_zero,add_zero,add_zero] at hz
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (q.initial_dist hw) ?_)
  rw [hz,rootState,pt_sub,sub_self,pt_fast_norm,
    ← show flat (ai p e-ub p) = flat (ai p e)-flat (ub p) from flatLI.map_sub _ _,norm_flat]
  exact ha

end BandRecovery


end FoldManifolds

