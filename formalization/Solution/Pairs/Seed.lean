module
public import Solution.Waves.Sources
public import Solution.Waves.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform first order Taylor estimates for translated elliptic data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {P P' v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}

def seedBend (p : Data) (N : ℝ) := N/rootGap p * (rootLip p+1)^2

theorem pairLift_zero (hg : EntranceData p n k) : pairLift p n k 0 = rootState p := by
  simp only [pairLift,Function.comp_apply,clip_zero,basePair,hg.zero,atBase_zero,rootState]

theorem plainSeed_diff (p : Data) (n : ℕ) (a : ℝ) (k : Critical) (w v : W) :
    plainSeed p n a k w - plainSeed p n a k v = pairLift p n k w - pairLift p n k v := by
  simp only [plainSeed,pairLift,Function.comp_apply,basePair,baseLift,pt_sub,add_sub_add_right_eq_sub,
    atBase,vOf,add_sub_add_left_eq_sub]

theorem plainSeed_pair (hg : EntranceData p n k) (a : ℝ) (hw : ‖w‖ < 2*p.r) :
    fderiv ℝ (plainSeed p n a k) w = fderiv ℝ (pairLift p n k) w := by
  ext1 v
  rw [plainSeed_derivative hg a hw,pairLift_derivative hg hw]

namespace RootStability
variable (h : RootStability p δ N)
include h

theorem bend : 0 ≤ seedBend p N :=
  mul_nonneg (div_nonneg h.nn h.gap.le) (sq_nonneg _)

theorem null_ball : ‖(0:W)‖ < 2*p.r := by rw [norm_zero]; linarith [h.radius]

variable (hg : EntranceData p n k)
include hg

theorem pair_change (hw : ‖w‖ < 2*p.r) (hv : ‖v‖ < 2*p.r) :
    ‖fderiv ℝ (pairLift p n k) w-fderiv ℝ (pairLift p n k) v‖ ≤ seedBend p N*‖w-v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.bend (norm_nonneg _))
    fun x => ?_
  rw [sub_apply,pairLift_derivative hg hw,pairLift_derivative hg hv,pt_sub,sub_self,pt_fast_norm]
  exact ContinuousLinearMap.le_of_opNorm_le _ (h.derivative_lip hg hw hv) x

theorem pair_remainder (hw : ‖w‖ < 2*p.r) :
    ‖pairLift p n k w-rootState p-fderiv ℝ (pairLift p n k) 0 w‖ ≤ seedBend p N*‖w‖^2 := by
  have hm := quadratic_remainder (u := pairLift p n k)
    (A := fderiv ℝ (pairLift p n k)) (convex_ball (0:W) (2*p.r))
    (mem_ball_zero_iff.mpr h.null_ball) (mem_ball_zero_iff.mpr hw) h.bend
    (fun _ hy => ((pairLift_smooth hg (mem_ball_zero_iff.mp hy)).differentiableAt
      one_ne_zero).hasFDerivAt)
    (fun _ hy => h.pair_change hg (mem_ball_zero_iff.mp hy) h.null_ball)
  rwa [pairLift_zero hg,sub_zero] at hm

theorem pair_ball (hw : ‖w‖ < 2*p.r) :
    ‖pairLift p n k w-rootState p‖ ≤ (rootLip p+1)*‖w‖ := by
  have hx := h.pair_lip hg hw h.null_ball
  rwa [pairLift_zero hg,sub_zero] at hx

theorem pair_region (q : ForceJets p l K b C M) (hw : ‖w‖ < 2*p.r)
    (hr : (rootLip p+1)*‖w‖ ≤ p.d) : pairLift p n k w ∈ fieldRegion K b 0 := by
  have hu := (h.pair_ball hg hw).trans hr
  have h₁ := (WithLp.norm_fst_le _ _).trans hu
  have h₂ := (WithLp.norm_snd_le _ _).trans hu
  rw [fast_sub,rootState,pt_fst] at h₁
  rw [slow_sub,rootState,pt_snd] at h₂
  have ha := (le_max_left _ _).trans h.sections.2.2.1.le
  refine q.region (by simpa using q.entry.le) ?_ ?_
  · refine (norm_le_norm_sub_add _ _).trans ((add_le_add_left h₁ _).trans ?_)
    rw [norm_flat]; linarith
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add_left h₂ _).trans ?_)
  rw [norm_flat,abs_of_pos q.entry]; linarith [q.entry,q.scale]

theorem pair_single (hj : 0 < j) (hk : keeps n j) :
    fderiv ℝ (pairLift p n k) 0 (modeLabel j) = singlePair j (rootSlope p j) 1 := by
  rw [pairLift_derivative hg h.null_ball,modeLabel_keep hj hk,modeLabel_ext hj,singlePair,one_smul]
  congr 1
  refine eq_of_coords fun i => ?_
  rw [h.base_multiplier hg,modeLabel_keep hj hk,modeLabel_ext hj,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
  obtain rfl|hi := eq_or_ne i j
  · rfl
  rw [ite_eq_right hi,mul_zero,mul_zero]

end RootStability

end FoldManifolds

