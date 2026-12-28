module
public import Solution.Frozen.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform linearization in all multiplier norms on a strong neighborhood
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

theorem LineDerivOn.of_hasFDerivAt {A : E → E →L[ℝ] X} {f : E → X} {S : Set E}
    (h : ∀ x ∈ S, HasFDerivAt f (A x) x) : LineDerivOn f A S := by
  intro a v t ht j
  have hu : HasDerivAt (fun s : ℝ => a + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add a
  exact (coeffCL j).hasFDerivAt.comp_hasDerivAt t ((h _ ht).comp_hasDerivAt t hu)

theorem partialScalar_smooth (hf : ContDiff ℝ ∞ F) (d : BoxPoint) :
    ContDiff ℝ ∞ (partialScalar F d) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (hf.contDiffAt.fderiv_right (by simp)).clm_apply contDiffAt_const

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem mulX_sub_left (u v z : X) :
    mulX p (u-v) z = mulX p u z - mulX p v z :=
  congrArg (fun L : X →L[ℝ] X => L z) ((productCL hh hL).map_sub u v)

theorem compositionD_variation (hs : s ∈ Icc (-p.h) p.h) (x y z : E) (e : ℝ) (F : Scalar) :
    ‖lower p s (compositionD hh hL F e x z - compositionD hh hL F e y z)‖ ≤
      productScale p * ‖composeX p (partialScalar F eU) e x -
        composeX p (partialScalar F eU) e y‖ * ‖lower p s z.fst‖ +
      productScale p * ‖composeX p (partialScalar F eV) e x -
        composeX p (partialScalar F eV) e y‖ * ‖lower p s z.snd‖ := by
  rw [compositionD_apply,compositionD_apply,add_sub_add_comm,← mulX_sub_left hh hL,
    ← mulX_sub_left hh hL,lower_add p hs.2]
  exact (norm_add_le _ _).trans (add_le_add (mulX_lower hh hL hs _ _)
    (mulX_lower hh hL hs _ _))

variable (ha : AlgebraBound p K) (hf : ContDiff ℝ ∞ F)
include ha hf

theorem composeX_global_smooth (e : ℝ) (x : E) : ContDiffAt ℝ ∞ (composeX p F e) x := by
  let b := K*‖x.fst‖ + K*‖x.snd‖ + |e| + 1
  have hk := one_pos.trans_le ha.1
  have hb : 0 < b := by unfold b; positivity
  have hx : x ∈ fieldRegion K b e := by
    have hu : 0 ≤ K*‖x.fst‖ := by positivity
    have hv : 0 ≤ K*‖x.snd‖ := by positivity
    exact ⟨by unfold b; linarith [abs_nonneg e],by unfold b; linarith [abs_nonneg e],
      by unfold b; linarith⟩
  apply contDiffAt_infty.mpr
  intro k
  obtain ⟨_,h⟩ := composeX_global_bounds hh hL ha hf hb e k
  exact h.smooth x hx

theorem compositionD_small (x : E) (e : ℝ) (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (-p.h) p.h, ∀ z : E,
      ‖lower p s (compositionD hh hL F e y z - compositionD hh hL F e x z)‖ ≤
        δ * ‖lower p s z.fst‖ + δ * ‖lower p s z.snd‖ := by
  have hc (d : BoxPoint) : ∀ᶠ y in 𝓝 x, productScale p *
      ‖composeX p (partialScalar F d) e y - composeX p (partialScalar F d) e x‖ < δ :=
    (((composeX_global hh hL ha (partialScalar_smooth hf d) e x).2.continuousAt.sub
      continuousAt_const).norm.const_mul _).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hc eU,hc eV] with y hu hv s hs z
  exact (compositionD_variation hh hL hs y x z e F).trans
    (add_le_add (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)))

theorem composeX_linearize (x : E) (e : ℝ) (hδ : 0 < δ) :
    ∃ r > 0, ∀ u ∈ ball x r, ∀ v ∈ ball x r, ∀ s ∈ Icc (-p.h) p.h,
      ‖lower p s (composeX p F e u - composeX p F e v - compositionD hh hL F e x (u-v))‖ ≤
        δ * ‖lower p s (u.fst-v.fst)‖ + δ * ‖lower p s (u.snd-v.snd)‖ := by
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp (compositionD_small hh hL ha hf x e hδ)
  let L := compositionD hh hL F e x
  have hg : LineDerivOn (fun y => composeX p F e y - L y)
      (fun y => compositionD hh hL F e y - L) (ball x r) :=
    .of_hasFDerivAt fun y _ => (composeX_global hh hL ha hf e y).2.sub L.hasFDerivAt
  refine ⟨r,hr,fun u hu v hv s hs => ?_⟩
  rw [map_sub,sub_sub_sub_comm]
  exact hg.lower_bound (convex_ball _ _) hs.2 hv hu fun t ht => hi ht s hs _

end FoldManifolds
