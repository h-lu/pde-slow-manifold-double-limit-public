module
public import Solution.Elliptic.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong graph norm and weighted bounds for the elliptic variation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

def baseFlux (p : Data) (n : ℕ) (k : Critical) (w : W) :=
  P n (composeX p p.R.f 0 (pairLift p n k w))

def rootFluxLip (p : Data) :=
  (rootGap p + |pb p|) * rootLip p + (rootGap p + |qb p|)

theorem EntranceData.flux (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (j : ℕ) :
    μ p j * baseLift p n k w j = baseFlux p n k w j :=
  (hg.elliptic _ (clip_mem_ballN n hw)).coeff j

namespace RootDomain
variable (h : RootDomain p δ)
include h

theorem flux_pos : 0 < rootFluxLip p := by
  have h₀ := h.gap
  have h₁ := one_pos.trans_le h.lip
  unfold rootFluxLip; positivity

theorem flux_smooth (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) :
    ContDiffAt ℝ 1 (baseFlux p n k) w := by
  have hp : pairLift p n k w ∈ ball (rootState p) δ := h.inside hg (clip_mem_ballN n hw)
  exact (projectionCL n).contDiff.contDiffAt.comp w
    (((h.smooth _ hp).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp w (pairLift_smooth hg hw))

theorem flux_bound (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) :
    ‖baseFlux p n k w‖ ≤ 1 :=
  (norm_P_le _ _).trans (h.force _ (h.inside hg (clip_mem_ballN n hw)))

theorem flux_lip (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r)
    (hw' : ‖w'‖ < 2*p.r) (hs : s ∈ Icc (-p.h) p.h) :
    ‖lower p s (baseFlux p n k w - baseFlux p n k w')‖ ≤
      rootFluxLip p * ‖lower p s (ext (w-w'))‖ := by
  let x := pairLift p n k w
  let y := pairLift p n k w'
  have hx : x ∈ ball (rootState p) δ := h.inside hg (clip_mem_ballN n hw)
  have hy : y ∈ ball (rootState p) δ := h.inside hg (clip_mem_ballN n hw')
  have hi := h.bound x hx y hy s hs
  have ht : ‖lower p s (x.snd - y.snd)‖ ≤ ‖lower p s (ext (w-w'))‖ := by
    change ‖lower p s (atBase p (clip n w) - atBase p (clip n w'))‖ ≤ _
    rw [atBase_sub,← clip_sub]
    exact lower_ext_clip hs.2 _ _
  have hu : ‖lower p s (x.fst-y.fst)‖ ≤ rootLip p * ‖lower p s (ext (w-w'))‖ :=
    h.lift_lip hg hw hw' hs
  have hr : composeX p p.R.f 0 x - composeX p p.R.f 0 y =
      rootLoad p x - rootLoad p y + pb p • (x.fst - y.fst) := by
    rw [rootLoad,rootLoad,sub_sub_sub_comm,smul_sub,sub_add_cancel]
  rw [baseFlux,baseFlux,← P_sub,lower_P _ hs.2]
  refine (norm_P_le _ _).trans ?_
  rw [hr,lower_add _ hs.2,lower_smul hs.2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,rootFluxLip]
  have hp := h.gap
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ rootGap p + |qb p| by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ rootGap p + |pb p| by positivity)]

theorem flux_derivative (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r)
    (hs : s ∈ Icc (-p.h) p.h) (z : W) :
    ‖lower p s (fderiv ℝ (baseFlux p n k) w z)‖ ≤ rootFluxLip p * ‖lower p s (ext z)‖ := by
  apply variation_bound (lowerCL hs.2)
    ((h.flux_smooth hg hw).differentiableAt one_ne_zero).hasFDerivAt z
  have hc : ContinuousAt (fun t : ℝ => ‖w + t • z‖) 0 := by fun_prop
  filter_upwards [self_mem_nhdsWithin,(hc.eventually (gt_mem_nhds (by simpa using hw))).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  refine (h.flux_lip hg ht' hw hs).trans_eq ?_
  rw [add_sub_cancel_left,show ext (t • z) = t • ext z from extLI.map_smul _ _,
    lower_smul hs.2,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < t from ht),mul_left_comm]

theorem derivative_row (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (z : W) (j : ℕ) :
    μ p j * fderiv ℝ (baseLift p n k) w z j = fderiv ℝ (baseFlux p n k) w z j := by
  have hu := ((coeffCL j).hasFDerivAt.comp w
    ((baseLift_smooth hg hw).differentiableAt one_ne_zero).hasFDerivAt).const_smul (μ p j)
  have hv := (coeffCL j).hasFDerivAt.comp w
    ((h.flux_smooth hg hw).differentiableAt one_ne_zero).hasFDerivAt
  have he := (hu.congr_of_eventuallyEq (f₁ := (coeffCL j) ∘ baseFlux p n k) (by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with a ha
    exact (hg.flux ha j).symm)).unique hv
  exact DFunLike.congr_fun he z

theorem derivative_tail (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r)
    (hs : s ∈ Icc (-p.h) p.h) (z : W) (hm : 0 < m) :
    let v := fderiv ℝ (baseLift p n k) w z
    ‖lower p s (v - P m v)‖ ≤
      inverseScale p * (m:ℝ)^(s-p.h-2) * (rootFluxLip p * ‖z‖) := by
  have hi := h.flux_derivative hg hw (s := p.h) ⟨by linarith [h.order],le_rfl⟩ z
  rw [lower_self,lower_self,norm_ext] at hi
  have hl := inverseScale_pos h.length
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
  apply two_orders_tail h.length hs hm
  intro j _
  rw [← abs_of_nonneg (μ_nonneg p j),← abs_mul,h.derivative_row hg hw z]

end RootDomain

end FoldManifolds

