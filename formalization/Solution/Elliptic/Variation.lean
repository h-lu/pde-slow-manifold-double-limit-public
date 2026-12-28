module
public import Solution.Elliptic.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variation of the elliptic datum on the full lifted label space
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

theorem variation_bound {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : V} {f : V → Y} {L : V →L[ℝ] Y} {B : ℝ} (A : Y →L[ℝ] Z)
    (hf : HasFDerivAt f L a) (v : V)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖A (f (a + t • v) - f a)‖ ≤ t*B) :
    ‖A (L v)‖ ≤ B := by
  have hh : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a
  have hh' : HasDerivAt (fun t : ℝ => f (a+t • v)) (L v) 0 :=
    (show HasFDerivAt f L (a + (0:ℝ) • v) by simpa).comp_hasDerivAt 0 hh
  have ht := (A.hasFDerivAt.comp_hasDerivAt _ hh').tendsto_slope_zero_right.norm
  apply le_of_tendsto ht
  filter_upwards [h,self_mem_nhdsWithin] with t h₁ h₂
  have hp : 0 < t := h₂
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,← map_sub,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_pos hp]
  exact (inv_mul_le_iff₀ hp).mpr h₁

def baseLift (p : Data) (n : ℕ) (k : Critical) : W → X := baseField p k ∘ clip n
def pairLift (p : Data) (n : ℕ) (k : Critical) : W → E := basePair p k ∘ clip n

theorem baseLift_apply (hw : w ∈ ballN n r) (k : Critical) :
    baseLift p n k w = baseField p k w := by simp only [baseLift,Function.comp_apply,hw.1]

theorem pairLift_apply (hw : w ∈ ballN n r) (k : Critical) :
    pairLift p n k w = basePair p k w := by simp only [pairLift,Function.comp_apply,hw.1]

theorem baseField_smooth (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r)) :
    ContDiffAt ℝ 1 (baseField p k) w :=
  (hg.smooth _ hw).comp w (f := atBase p) (contDiffAt_const.add extLI.contDiff.contDiffAt)

theorem baseLift_smooth (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) :
    ContDiffAt ℝ 1 (baseLift p n k) w :=
  (baseField_smooth hg (clip_mem_ballN n hw)).comp w (f := clip n) (clipCL n).contDiff.contDiffAt

theorem pairLift_smooth (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) :
    ContDiffAt ℝ 1 (pairLift p n k) w := by
  have hc : ContDiffAt ℝ 1 (atBase p ∘ clip n) w :=
    (contDiffAt_const.add extLI.contDiff.contDiffAt : ContDiffAt ℝ 1 (atBase p) _).comp
      w (f := clip n) (clipCL n).contDiff.contDiffAt
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff.contDiffAt.comp w
    ((baseLift_smooth hg hw).prodMk hc)

theorem lower_ext_clip (hs : s ≤ p.h) (n : ℕ) (w : W) :
    ‖lower p s (ext (clip n w))‖ ≤ ‖lower p s (ext w)‖ := by
  rw [ext_clip,lower_P _ hs]
  exact norm_P_le _ _

namespace RootDomain
variable (h : RootDomain p δ)
include h

theorem lift_lip (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r)
    (hw' : ‖w'‖ < 2*p.r) (hs : s ∈ Icc (-p.h) p.h) :
    ‖lower p s (baseLift p n k w - baseLift p n k w')‖ ≤ rootLip p * ‖lower p s (ext (w-w'))‖ := by
  have hi := h.lip_order hg (clip_mem_ballN n hw) (clip_mem_ballN n hw') hs
  rw [← clip_sub] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (lower_ext_clip hs.2 _ _) (zero_le_one.trans h.lip))

theorem derivative (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r)
    (hs : s ∈ Icc (-p.h) p.h) (z : W) :
    ‖lower p s (fderiv ℝ (baseLift p n k) w z)‖ ≤ rootLip p * ‖lower p s (ext z)‖ := by
  apply variation_bound (lowerCL hs.2)
    ((baseLift_smooth hg hw).differentiableAt one_ne_zero).hasFDerivAt z
  have hc : ContinuousAt (fun t : ℝ => ‖w + t • z‖) 0 := by fun_prop
  filter_upwards [self_mem_nhdsWithin,(hc.eventually (gt_mem_nhds (by simpa using hw))).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  refine (h.lift_lip hg ht' hw hs).trans_eq ?_
  rw [add_sub_cancel_left,show ext (t • z) = t • ext z from extLI.map_smul _ _,
    lower_smul hs.2,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < t from ht),mul_left_comm]

theorem derivative_strong (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) :
    ‖fderiv ℝ (baseLift p n k) w‖ ≤ rootLip p := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans h.lip) fun z => ?_
  simpa only [lower_self,norm_ext] using h.derivative hg hw
    (s := p.h) ⟨by linarith [h.order],le_rfl⟩ z

end RootDomain

end FoldManifolds
