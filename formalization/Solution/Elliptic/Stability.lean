module
public import Solution.Elliptic.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dependence of entrance derivatives on the label and the Galerkin rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

structure RootStability (p : Data) (δ M : ℝ) : Prop extends RootDomain p δ where
  nn : 0 ≤ M
  load : ∀ x ∈ ball (rootState p) δ, ∀ y ∈ ball (rootState p) δ,
    ‖fderiv ℝ (rootLoad p) x - fderiv ℝ (rootLoad p) y‖ ≤ M*‖x-y‖

theorem Sections.root_stability (hs : Sections p) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (ha : AlgebraBound p K) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ᶠ r in 𝓝[>] (0:ℝ), RootStability {p with r := r} δ M := by
  obtain ⟨a,ha₀,hr⟩ := hs.root_domain hh hL ha
  obtain ⟨_,h⟩ := hr.exists
  have hp : RootPatch p a := h.resize p.r
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (rootLoad p)) (rootState p) :=
    (hp.load_smooth (mem_ball_self ha₀)).fderiv_right (by simp)
  obtain ⟨M,S,hS,hM⟩ := hd.exists_lipschitzOnWith
  obtain ⟨b,hb,ht⟩ := Metric.mem_nhds_iff.mp hS
  have hδ := lt_min ha₀ hb
  have hc : ContinuousAt (fun r : ℝ => (rootLip p+1)*(2*r)) 0 := by fun_prop
  refine ⟨_,hδ,M,M.coe_nonneg,?_⟩
  filter_upwards [hr,(hc.eventually (gt_mem_nhds (show
    (rootLip p+1)*(2*0) < min a b / 2 by linarith))).filter_mono nhdsWithin_le_nhds] with r hg hi
  refine ⟨⟨hg.restrict ⟨hδ,min_le_left _ _⟩,hg.radius,hi,
    fun x hx => hg.force _ (ball_subset_ball (min_le_left _ _) hx)⟩,M.coe_nonneg,fun x hx y hy => ?_⟩
  have h₀ := hM.dist_le_mul x (ht (ball_subset_ball (min_le_right _ _) hx))
    y (ht (ball_subset_ball (min_le_right _ _) hy))
  rw [dist_eq_norm,dist_eq_norm] at h₀
  exact h₀

theorem shifted_project {a a' b b' : X}
    (h₁ : ∀ j, (μ p j - pb p) * a j = P n b j)
    (h₂ : ∀ j, (μ p j - pb p) * a' j = P m b' j)
    (hnm : Subrank n m) (j : ℕ) :
    (μ p j - pb p) * (a - P n a') j = P n (b-b') j := by
  rw [lp.coeFn_sub,Pi.sub_apply,mul_sub,h₁,P_sub,lp.coeFn_sub,Pi.sub_apply]
  congr 1
  rw [← hnm.project b',P_apply,P_apply]
  split
  · exact h₂ j
  · rw [mul_zero]

namespace RootStability
variable (h : RootStability p δ M) {k' : Critical}
include h

theorem derivative_diff (hg : EntranceData p n k) (hg' : EntranceData p m k')
    (hnm : Subrank n m) (hw : ‖w‖ < 2*p.r) (hw' : ‖w'‖ < 2*p.r)
    (z : W) (hz : clip n z = clip m z) :
    let a := fderiv ℝ (baseLift p n k) w z
    let a' := fderiv ℝ (baseLift p m k') w' z
    ‖a-a'‖ ≤ M / rootGap p * ‖pairLift p n k w - pairLift p m k' w'‖ *
      ((rootLip p+1)*‖z‖) + 2 * ‖a' - P n a'‖ := by
  intro a a'
  let x := pairLift p n k w
  let y := pairLift p m k' w'
  let u := fderiv ℝ (pairLift p n k) w z
  let v := fderiv ℝ (pairLift p m k') w' z
  let L := fderiv ℝ (rootLoad p)
  have hx : x ∈ ball (rootState p) δ := h.inside hg (clip_mem_ballN n hw)
  have hy : y ∈ ball (rootState p) δ := h.inside hg' (clip_mem_ballN m hw')
  have ht : 2*rootGap p*‖a - P n a'‖ ≤ ‖L x u - L y v‖ := by
    have hi := shifted_coercive (s := p.h) le_rfl h.sections.2.2.2.2.1
      (shifted_project (h.linear_row hg hw z) (h.linear_row hg' hw' z) hnm)
    rw [lower_self,lower_self] at hi
    exact hi.trans (norm_P_le _ _)
  have hb : ‖L x (u-v)‖ ≤ rootGap p*‖a-a'‖ := by
    have hi := h.load_bound hx (u-v) (s := p.h) ⟨by linarith [h.order],le_rfl⟩
    have hu : u = pt a (ext (clip n z)) := pairLift_derivative hg hw z
    have hv : v = pt a' (ext (clip m z)) := pairLift_derivative hg' hw' z
    rw [lower_self,lower_self,lower_self] at hi
    have he : u-v = pt (a-a') 0 := by rw [hu,hv,pt_sub,hz,sub_self]
    rw [he,pt_fst,pt_snd,norm_zero,mul_zero,add_zero,← he] at hi
    exact hi
  have hc : ‖(L x - L y) v‖ ≤ M*‖x-y‖*((rootLip p+1)*‖z‖) :=
    ((L x - L y).le_opNorm v).trans (mul_le_mul (h.load _ hx _ hy)
      (h.pair_norm hg' hw' z) (norm_nonneg _) (mul_nonneg h.nn (norm_nonneg _)))
  have hd := (norm_add_le (L x (u-v)) ((L x - L y) v)).trans (add_le_add hb hc)
  rw [map_sub,sub_apply,sub_add_sub_cancel] at hd
  change ‖a-a'‖ ≤ M/rootGap p * ‖x-y‖ * _ + _
  apply le_of_mul_le_mul_left _ h.gap
  rw [mul_add,← mul_assoc,← mul_assoc (rootGap p) (M / rootGap p),mul_div_cancel₀ _ h.gap.ne']
  have he := norm_sub_le (a-P n a') (a'-P n a')
  rw [sub_sub_sub_cancel_right] at he
  linarith [mul_le_mul_of_nonneg_left he h.gap.le]

theorem derivative_kept (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (z : W) :
    P n (fderiv ℝ (baseLift p n k) w z) = fderiv ℝ (baseLift p n k) w z := by
  apply P_eq_iff.mpr
  intro j hj
  have he := h.linear_row hg hw z j
  rw [P_apply,ite_eq_right hj] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_pos.mpr
    (h.sections.2.2.2.2.1.trans_le (μ_nonneg p j))).ne'

theorem pair_lip (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (hw' : ‖w'‖ < 2*p.r) :
    ‖pairLift p n k w - pairLift p n k w'‖ ≤ (rootLip p+1)*‖w-w'‖ := by
  have hl := h.lift_lip hg hw hw' (s := p.h) ⟨by linarith [h.order],le_rfl⟩
  rw [lower_self,lower_self,norm_ext] at hl
  change ‖pt (baseLift p n k w) (atBase p (clip n w)) -
    pt (baseLift p n k w') (atBase p (clip n w'))‖ ≤ _
  rw [pt_sub,atBase_sub,← clip_sub,add_mul,one_mul]
  exact (norm_pt_le _ _).trans (add_le_add hl ((norm_ext _).trans_le (norm_clip_le _ _)))

theorem derivative_lip (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r)
    (hw' : ‖w'‖ < 2*p.r) :
    ‖fderiv ℝ (baseLift p n k) w - fderiv ℝ (baseLift p n k) w'‖ ≤
      M/rootGap p * (rootLip p+1)^2 * ‖w-w'‖ := by
  have h₀ := h.gap
  have h₁ := h.nn
  have h₂ := one_pos.trans_le h.lip
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hi := h.derivative_diff hg hg (.refl n) hw hw' z rfl
  dsimp only at hi
  rw [h.derivative_kept hg hw',sub_self,norm_zero,mul_zero,add_zero] at hi
  refine hi.trans (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.pair_lip hg hw hw') (by positivity)) (by positivity)) ?_)
  exact le_of_eq (by ring)

end RootStability

end FoldManifolds
