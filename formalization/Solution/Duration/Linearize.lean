module
public import Solution.Duration.Section
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Implicit differentiation at the fixed-label exit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M R L t r δ d H c a u s T : ℝ}
  {S : Family} {y z v w : W} {x x' h : D} {V : Set D} {A B : Col}

theorem aMean_scale_time (A : Col) (t : ℝ) :
    aMean (A (par t 0)) = t * aMean (A (par 1 0)) := by
  have he : par t 0 = t • par 1 0 := by
    apply par_ext <;> simp
  rw [he,map_smul]
  exact aMeanCL.map_smul _ _

theorem time_of_zero (hc : 0 < c) (ha : c ≤ aMean (A (par 1 0)))
    (hz : aMean (A (par t v)) = 0) (s : ℝ) :
    |t-s| ≤ |aMean (A (par s v))|/c := by
  have he : (t-s)*aMean (A (par 1 0)) = -aMean (A (par s v)) := by
    rw [← aMean_scale_time,← sub_self v,← par_sub,map_sub]
    change aMeanCL (A (par t v) - A (par s v)) = _
    rw [map_sub,show aMeanCL (A (par t v)) = 0 from hz,zero_sub]
    rfl
  rw [le_div_iff₀ hc]
  refine (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans_eq ?_
  rw [← abs_of_pos (hc.trans_le ha),← abs_mul,he,abs_neg]

namespace FirstFamily
variable (q : FirstFamily p e c K S)
include q

theorem tangency (n : ℕ) (hw : ‖w‖ < p.r) (v : W) :
    aMean (sectionCol S e n w (par (fderiv ℝ (sectionTime S e n) w v) v)) = 0 := by
  have hd := (((q.smooth n hw).differentiableAt one_ne_zero).hasFDerivAt)
  have hi : HasFDerivAt (sectionPoint S e n)
      (parTime ∘L fderiv ℝ (sectionTime S e n) w + parLabel) w := by
    have he : sectionPoint S e n = fun z => parTime (sectionTime S e n z) + parLabel z := by
      ext1 z; simp [sectionPoint,par_add]
    rw [he]
    exact (parTime.hasFDerivAt.comp w hd).add parLabel.hasFDerivAt
  have ha := ((q.control n).2 _ (q.point n hw)).1
  have hg := (aMeanCL.hasFDerivAt.comp _ (ha.differentiableAt one_ne_zero).hasFDerivAt).comp w hi
  have hconst := hg.congr_of_eventuallyEq (f₁ := fun _ => p.ρ) (by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with y hy
    exact (q.first n hy).2.1.symm)
  have he := hconst.unique (hasFDerivAt_const _ _)
  have hh := congrArg (fun B : W →L[ℝ] ℝ => B v) he
  simp only [ContinuousLinearMap.comp_apply,add_apply,parTime_apply,
    parLabel_apply,par_add,add_zero,zero_add] at hh
  exact hh

theorem duration_bound (n : ℕ) (hw : ‖w‖ < p.r) :
    ‖fderiv ℝ (sectionTime S e n) w‖ ≤ K/c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg q.pos.le q.speed.le)
  intro v
  have ht := time_of_zero q.speed (q.positive n hw) (q.tangency n hw v) 0
  rw [sub_zero] at ht
  rw [Real.norm_eq_abs,div_mul_eq_mul_div]
  refine ht.trans (div_le_div_of_nonneg_right ((aMean_col _ _).trans ?_) q.speed.le)
  rw [par_norm]
  exact mul_le_mul_of_nonneg_right (q.bound n hw) (norm_nonneg _)

theorem duration_lip (n : ℕ) (hw : ‖w‖ < p.r) (hv : ‖v‖ < p.r) :
    |sectionTime S e n w - sectionTime S e n v| ≤ K/c * ‖w-v‖ :=
  (convex_ball (0:W) p.r).norm_image_sub_le_of_norm_fderiv_le
    (fun _ h => (q.smooth n (mem_ball_zero_iff.mp h)).differentiableAt one_ne_zero)
    (fun _ h => q.duration_bound n (mem_ball_zero_iff.mp h))
    (mem_ball_zero_iff.mpr hv) (mem_ball_zero_iff.mpr hw)

theorem duration_sensitivity (n m : ℕ) (hw : ‖w‖ < p.r) :
    ‖fderiv ℝ (sectionTime S e n) w - fderiv ℝ (sectionTime S e m) w‖ ≤
      ‖sectionCol S e n w-sectionCol S e m w‖*((K/c+1)/c) := by
  have := q.pos
  have := q.speed
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let u := par (fderiv ℝ (sectionTime S e m) w v) v
  have hu : ‖u‖ ≤ K/c+1 := by
    refine (norm_par_le _ _).trans ?_
    have ht := ContinuousLinearMap.le_of_opNorm_le _ (q.duration_bound m hw) v
    rw [hv,mul_one,Real.norm_eq_abs] at ht
    rw [hv]
    exact add_le_add ht le_rfl
  have ha := aMean_col_diff (sectionCol S e n w) (sectionCol S e m w) u
  have hm : aMean (sectionCol S e m w u) = 0 := q.tangency m hw v
  rw [hm,sub_zero] at ha
  rw [sub_apply,Real.norm_eq_abs,← mul_div_assoc]
  exact (time_of_zero q.speed (q.positive n hw) (q.tangency n hw v) _).trans
    (div_le_div_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) q.speed.le)

end FirstFamily


end FoldManifolds
