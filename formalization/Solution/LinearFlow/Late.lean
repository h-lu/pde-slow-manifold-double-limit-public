module
public import Solution.LinearFlow.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delayed velocity bound independent of the initial generator norm
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t s K B R : ℝ} {Y Z F G : Path} {x y : E}

variable {V : Path}

theorem Evolution.scaled_velocity (hv : Evolution p n e l u V G) (hf : TimeCurve l u F G)
    (hi : Compatible p e x (F l) (V l)) (he : 0 ≤ e) (ht : t ∈ Icc l u) :
    (t-l) • V t = dilateHeat p e (t-l) x + ∫ r in l..t, dilatedLoad p e l t F G r := by
  have hI := dilatedLoad_integrable p e hf ht
  apply pt_ext <;> apply eq_of_coords <;> intro j
  · have hh := (hv.2.2.2.2 j).1.scaled_velocity ((fastRow j).continuous.comp_continuousOn hv.2.1)
      (hf.map (fastRow j)) (hi j).1 ht
    change (fastRow j) ((t-l) • V t) = (fastRow j) (_ + _)
    rw [map_add,map_smul,← (fastRow j).intervalIntegral_comp_comm hI]
    refine hh.trans (congrArg₂ (· + ·) (dilateHeat_fst p e (sub_nonneg.mpr ht.1) x j).symm ?_)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro r hr
    dsimp only [Function.comp_apply,dilatedLoad]
    rw [map_add,map_add,map_smul]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (heatPair_fst p e (sub_nonneg.mpr hr.2) (F r) j).symm
      (dilateHeat_fst p e (sub_nonneg.mpr hr.2) (F r) j).symm)
        (congrArg ((r-l) * ·) (heatPair_fst p e (sub_nonneg.mpr hr.2) (G r) j).symm)
  · have hh := (hv.2.2.2.2 j).2.scaled_velocity ((slowRow j).continuous.comp_continuousOn hv.2.1)
      (hf.map (slowRow j)) (hi j).2 ht
    change (slowRow j) ((t-l) • V t) = (slowRow j) (_ + _)
    rw [map_add,map_smul,← (slowRow j).intervalIntegral_comp_comm hI]
    refine hh.trans (congrArg₂ (· + ·) (dilateHeat_snd _ he (sub_nonneg.mpr ht.1) _ _).symm ?_)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro r hr
    dsimp only [Function.comp_apply,dilatedLoad]
    rw [map_add,map_add,map_smul]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (heatPair_snd p he (sub_nonneg.mpr hr.2) (F r) j).symm
      (dilateHeat_snd p he (sub_nonneg.mpr hr.2) (F r) j).symm)
        (congrArg ((r-l) * ·) (heatPair_snd p he (sub_nonneg.mpr hr.2) (G r) j).symm)

theorem dilatedLoad_norm (p : Data) (e t : ℝ) (hr : s ∈ Icc l u)
    (hf : ‖F s‖ ≤ B) (hg : ‖G s‖ ≤ R + K*‖V s‖) (hR : 0 ≤ R) :
    ‖dilatedLoad p e l t F G s‖ ≤ (2*B + (u-l)*R) + K*((s-l)*‖V s‖) := by
  have hs := sub_nonneg.mpr hr.1
  unfold dilatedLoad
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((heatPair_norm _ _ _ _).trans hf) ((dilateHeat_norm _ _ _ _).trans hf)))
    (le_refl _)).trans ?_)
  rw [norm_smul,Real.norm_of_nonneg hs]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    ((heatPair_norm _ _ _ _).trans hg) hs) _).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 l) hR]

theorem Evolution.delay_estimate (hv : Evolution p n e l u V G) (hf : TimeCurve l u F G)
    (hi : Compatible p e x (F l) (V l)) (he : 0 ≤ e)
    (hb : 0 ≤ B) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hF : ∀ r ∈ Icc l u, ‖F r‖ ≤ B) (hG : ∀ r ∈ Icc l u, ‖G r‖ ≤ R + K*‖V r‖)
    (ht : t ∈ Icc l u) :
    (t-l)*‖V t‖ ≤ Real.exp (K*(t-l)) * (‖x‖ + (u-l)*(2*B + (u-l)*R)) := by
  let D := 2*B + (u-l)*R
  have hd : 0 ≤ D := by have := sub_nonneg.mpr hv.1; unfold D; positivity
  have hc : ContinuousOn (fun r => (r-l)*‖V r‖) (Icc l u) :=
    (continuousOn_id.sub continuousOn_const).mul hv.2.1.norm
  refine gronwall_integral hK hc (A := ‖x‖ + (u-l)*D) (fun a ha => ?_) ht
  have hj := ((hc.const_mul K).mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc
    (μ := volume) ha.1
  have hi' : ‖∫ s in l..a, dilatedLoad p e l a F G s‖ ≤ ∫ s in l..a, D + K*((s-l)*‖V s‖) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ha.1
      (Eventually.of_forall fun s hs => ?_) (intervalIntegrable_const.add hj)
    have hu := Icc_subset_Icc_right ha.2 (Ioc_subset_Icc_self hs)
    exact dilatedLoad_norm p e a hu (hF _ hu) (hG _ hu) hR
  rw [intervalIntegral.integral_add intervalIntegrable_const hj,intervalIntegral.integral_const,
    smul_eq_mul] at hi'
  rw [← Real.norm_of_nonneg (sub_nonneg.mpr ha.1),← norm_smul,
    hv.scaled_velocity hf hi he ha,add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (dilateHeat_norm _ _ _ _)
    (hi'.trans (add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_sub_right ha.2 l) hd) _)))


end FoldManifolds
