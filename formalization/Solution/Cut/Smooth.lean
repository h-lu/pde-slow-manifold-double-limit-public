module
public import Solution.Cut.Weights
public import Solution.Elliptic.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A genuine continuously differentiable prefix cutoff on infinite sequences
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s t e : ℝ} {n j l : ℕ} {x y z : X}

variable (hχ : Cutoff p.χ) (hd : 0 < p.d)
include hχ hd

theorem cutD_lipschitz (h : RadialBound p M) (x y : X) :
    ‖cutD hχ hd x - cutD hχ hd y‖ ≤ cutSecond p M * ‖x-y‖ := by
  have hm := JetBounds.nn h
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold cutSecond; positivity) fun z => ?_
  rw [sub_apply]
  simpa only [add_sub_cancel_right,lower_self] using cutD_weighted hχ hd h
    (s := p.h) le_rfl (t := p.h) le_rfl x y z

theorem cutD_continuous : Continuous (cutD hχ hd) := by
  obtain ⟨M,h⟩ := radialCut_jets hχ hd 2
  have hm := h.nn
  exact (LipschitzWith.of_dist_le_mul (K := ⟨cutSecond p M,by unfold cutSecond; positivity⟩)
    (fun x y => by simpa only [dist_eq_norm] using! cutD_lipschitz hχ hd h x y)).continuous

theorem cut_hasFDerivAt (x : X) :
    HasFDerivAt (cut p) (cutD hχ hd x) x :=
  (cut_lines hχ hd).hasFDerivAt univ_mem (cutD_continuous hχ hd).continuousAt

theorem cut_smooth : ContDiff ℝ 1 (cut p) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (cut_hasFDerivAt hχ hd x).differentiableAt,?_⟩
  rw [show fderiv ℝ (cut p) = cutD hχ hd from funext fun x =>
    (cut_hasFDerivAt hχ hd x).fderiv]
  exact cutD_continuous hχ hd

theorem cutD_order (hs : s ≤ p.h) (x z : X) :
    ‖lower p s (cutD hχ hd x z)‖ ≤
      (1+4*(profileConstant p.χ : ℝ))*‖lower p s z‖ := by
  apply variation_bound (lowerCL hs) (cut_hasFDerivAt hχ hd x) z
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (cut_lipschitz hχ (profileConstant_spec hχ) hd hs _ _).trans_eq ?_
  rw [add_sub_cancel_left,lower_smul hs,norm_smul,Real.norm_eq_abs,abs_of_pos
    (show 0 < t from ht),mul_left_comm]

theorem cutD_input (h : RadialBound p M) (hs : s ≤ p.h) (x y z : X) :
    ‖lower p s (cutD hχ hd x z - cutD hχ hd y z)‖ ≤
      cutSecond p M * ‖lower p s (x-y)‖ * ‖z‖ := by
  simpa only [add_sub_cancel_right,lower_self] using cutD_weighted hχ hd h hs
    (t := p.h) le_rfl x y z

theorem cutD_direction (h : RadialBound p M) (hs : s ≤ p.h) (x y z : X) :
    ‖lower p s (cutD hχ hd x z - cutD hχ hd y z)‖ ≤
      cutSecond p M * ‖x-y‖ * ‖lower p s z‖ := by
  simpa only [add_sub_cancel_left,lower_self] using cutD_weighted hχ hd h
    (s := p.h) le_rfl hs x y z

end FoldManifolds
