module
public import Solution.Variation.Charge
public import Solution.Cut.Bounds
public import Solution.Mixed.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passage from mixed differences to the true derivative of the reaction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t i K b C M H D A B U V a : ℝ} {n l j k : ℕ}
  {x y w : E} {z : ℝ × E}

theorem StepSource.limit {f : ℝ → E} {L R : ℝ}
    (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 y))
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), StepSource p e j L R x (f t)) :
    StepSource p e j L R x y := by
  refine ⟨le_of_tendsto hf.norm (hs.mono fun _ h => h.1),
    le_of_tendsto (slowCL.continuous.continuousAt.tendsto.comp hf).norm
      (hs.mono fun _ h => h.2.1),fun k hk => ?_⟩
  exact le_of_tendsto ((fastRow k).continuous.continuousAt.tendsto.comp hf).abs
    (hs.mono fun _ h => h.2.2 k hk)

theorem ForceJets.step_feedback (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (he' : e ≤ 1/16) (hj : 0 < j) (ht : t ∈ stepInterval p e)
    (hi : i ∈ Icc (-p.h) p.h) (n : ℕ) (x v : E) :
    StepSource p e j (forceLip p l b C) (remoteBase p l b C e)
      (obs p i v) (obs p i (rhsJac p n e t x (0,v))) := by
  have hg : HasDerivAt (fun r : ℝ => (t,x+r • v)) (0,v) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) t).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hd : HasDerivAt (fun r : ℝ => cutForce p n e t (x+r • v))
      (rhsJac p n e t x (0,v)) 0 := by
    have hh : HasFDerivAt (rhsMap p n e) (rhsJac p n e t x) (t,x+(0:ℝ) • v) := by
      rw [zero_smul,add_zero]
      exact ((h.rhs_smooth he ht n x).differentiableAt one_ne_zero).hasFDerivAt
    exact hh.comp_hasDerivAt 0 hg
  apply StepSource.limit ((obs_continuous hi.2).continuousAt.tendsto.comp hd.tendsto_slope_zero_right)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hu := (h.step_source he he' hj ht hi n (x+s • v) x).scale s⁻¹
  simp only [add_sub_cancel_left,obs_smul hi.2,inv_smul_smul₀ hs'.ne'] at hu
  simpa only [Function.comp_apply,zero_add,zero_smul,add_zero,obs_smul hi.2] using hu

/-- Projected bounds used for both a Jacobian difference and its average. -/
structure ShiftRows (p : Data) (e : ℝ) (j : ℕ) (U V : ℝ) (x : E) : Prop where
  total : ‖x‖ ≤ 2*U
  slow : ‖x.snd‖ ≤ e*U
  fast : ∀ k, CloseFast p e j k → |x.fst k| ≤ V

theorem ShiftRows.scale {U' V' : ℝ} (h : ShiftRows p e j U V x) (he : 0 ≤ e)
    (hu : |a| *U ≤ U') (hv : |a| *V ≤ V') : ShiftRows p e j U' V' (a • x) := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h.total (abs_nonneg _)).trans ?_
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hu (by norm_num)
  · rw [WithLp.smul_snd,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h.slow (abs_nonneg _)).trans ?_
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hu he
  · intro k hk
    rw [WithLp.smul_fst,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.fast _ hk) (abs_nonneg _)).trans hv

theorem ShiftRows.average {f f' : ℝ → E} (hd : ∀ r, HasDerivAt f (f' r) r)
    (hb : ∀ r, ShiftRows p e j U V (f' r)) : ShiftRows p e j U V (f 1 - f 0) := by
  have hl {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : E →L[ℝ] Y)
      {c : ℝ} (hc : ∀ r, ‖T (f' r)‖ ≤ c) : ‖T (f 1 - f 0)‖ ≤ c := by
    rw [map_sub]
    simpa only [Function.comp_apply,sub_zero,norm_one,mul_one] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun a _ => (T.hasFDerivAt.comp_hasDerivAt a (hd a)).hasDerivWithinAt)
        (fun a _ => hc a) (convex_Icc (0:ℝ) 1)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  exact ⟨hl (.id ℝ E) (fun r => (hb r).total),hl slowCL (fun r => (hb r).slow),fun k hk =>
    (Real.norm_eq_abs _).symm.le.trans (hl (fastRow k) fun r =>
      (Real.norm_eq_abs _).trans_le ((hb r).fast k hk))⟩

end FoldManifolds
