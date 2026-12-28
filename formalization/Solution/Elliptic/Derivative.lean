module
public import Solution.Elliptic.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The projected elliptic variational equation in shifted form
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

theorem pt_fderiv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → X} {x : V} {F G : V →L[ℝ] X}
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x) (v : V) :
    fderiv ℝ (fun a => pt (f a) (g a)) x v = pt (F v) (G v) := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.hasFDerivAt.comp x
    (hf.prodMk hg)
  exact DFunLike.congr_fun h.fderiv v

theorem pairLift_derivative (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (z : W) :
    fderiv ℝ (pairLift p n k) w z =
      pt (fderiv ℝ (baseLift p n k) w z) (ext (clip n z)) :=
  pt_fderiv ((baseLift_smooth hg hw).differentiableAt one_ne_zero).hasFDerivAt
    ((extLI.toContinuousLinearMap.hasFDerivAt.comp w (clipCL n).hasFDerivAt).const_add (flat p.b)) z

theorem RootPatch.load_smooth (h : RootPatch p δ) (hx : x ∈ ball (rootState p) δ) :
    ContDiffAt ℝ ∞ (rootLoad p) x :=
  (h.smooth _ hx).sub ((pb p • fastCL).contDiff.contDiffAt)

theorem RootPatch.load_bound (h : RootPatch p δ) (hx : x ∈ ball (rootState p) δ) (y : E)
    (hs : s ∈ Icc (-p.h) p.h) :
    ‖lower p s (fderiv ℝ (rootLoad p) x y)‖ ≤
      rootGap p * ‖lower p s y.fst‖ + (rootGap p + |qb p|)*‖lower p s y.snd‖ := by
  apply variation_bound (lowerCL hs.2)
    ((h.load_smooth hx).differentiableAt (by simp)).hasFDerivAt y
  have hc : ContinuousAt (fun t : ℝ => x + t • y) 0 := by fun_prop
  have hh := hc.eventually (isOpen_ball.eventually_mem (by simpa using hx :
    x + (0:ℝ) • y ∈ ball (rootState p) δ))
  filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with t ht ht'
  refine (h.bound _ ht' x hx s hs).trans_eq ?_
  have ht₀ : 0 < t := ht
  rw [WithLp.add_fst,WithLp.add_snd,add_sub_cancel_left,add_sub_cancel_left,
    WithLp.smul_fst,WithLp.smul_snd,lower_smul hs.2,lower_smul hs.2,
    norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht₀]
  ring

namespace RootDomain
variable (h : RootDomain p δ)
include h

theorem pair_norm (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (z : W) :
    ‖fderiv ℝ (pairLift p n k) w z‖ ≤ (rootLip p + 1)*‖z‖ := by
  rw [pairLift_derivative hg hw z,add_mul,one_mul]
  have hu := h.derivative_strong hg hw
  exact (norm_pt_le _ _).trans (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ hu _)
    ((norm_ext _).trans_le (norm_clip_le _ _)))

theorem linear_row (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (z : W) (j : ℕ) :
    (μ p j - pb p) * fderiv ℝ (baseLift p n k) w z j =
      P n (fderiv ℝ (rootLoad p) (pairLift p n k w) (fderiv ℝ (pairLift p n k) w z)) j := by
  have hu := ((coeffCL j).hasFDerivAt.comp w
    ((baseLift_smooth hg hw).differentiableAt one_ne_zero).hasFDerivAt).const_smul (μ p j - pb p)
  have hv := (coeffCL j).hasFDerivAt.comp w ((projectionCL n).hasFDerivAt.comp w
    (((h.load_smooth (h.inside hg (clip_mem_ballN n hw))).differentiableAt
      (by simp)).hasFDerivAt.comp w (f := pairLift p n k)
        ((pairLift_smooth hg hw).differentiableAt one_ne_zero).hasFDerivAt))
  have he := (hu.congr_of_eventuallyEq
    (f₁ := (coeffCL j) ∘ (projectionCL n) ∘ rootLoad p ∘ pairLift p n k) (by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with a ha
      exact ((hg.elliptic _ (clip_mem_ballN n ha)).shifted j).symm)).unique hv
  exact DFunLike.congr_fun he z

end RootDomain

end FoldManifolds
