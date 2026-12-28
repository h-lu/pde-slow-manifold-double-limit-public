module
public import Solution.Traverse.Leading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform small initial ball for the true low-label path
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

theorem wave_lip (x y : E) : waveSize x ≤ waveSize y + 2*‖x-y‖ := by
  have ha := norm_le_norm_sub_add (Q x.fst) (Q y.fst)
  have hb := norm_le_norm_sub_add (Q x.snd) (Q y.snd)
  have h₁ : ‖Q x.fst - Q y.fst‖ ≤ ‖x-y‖ := by
    rw [← Q_sub]; exact (norm_Q_le _).trans (WithLp.norm_fst_le _ (x-y))
  have h₂ : ‖Q x.snd - Q y.snd‖ ≤ ‖x-y‖ := by
    rw [← Q_sub]; exact (norm_Q_le _).trans (WithLp.norm_snd_le _ (x-y))
  unfold waveSize
  linarith

theorem wave_root (p : Data) : waveSize (rootState p) = 0 := by
  simp [waveSize,rootState,Q]

theorem aMean_root (p : Data) : aMean (rootState p) = ub p := by
  simp [aMean,rootState,flat_apply]

def launchCost (p : Data) (l : ℕ) (b C : ℝ) :=
  Real.exp (forceLip p l b C) * (rootLip p + 1)

namespace RecoveryPlan
variable (q : RecoveryPlan p l n K b C M e H N E₀ δ S)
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

end RecoveryPlan

end FoldManifolds
