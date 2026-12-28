module
public import Solution.Elliptic.Linearize
public import Solution.Limits.Healthy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A neighborhood of the entrance root with a uniformly absorbable fast residual
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

def rootState (p : Data) := pt (flat (ub p)) (flat p.b)
def rootLoad (p : Data) (x : E) := composeX p p.R.f 0 x - pb p • x.fst
def rootGap (p : Data) := -pb p / 2

structure RootPatch (p : Data) (r : ℝ) : Prop where
  order : 1/2 < p.h
  length : 0 < p.L
  sections : Sections p
  pos : 0 < r
  regular : ∀ x ∈ ball (rootState p) r, Regular p 0 x
  smooth : ∀ x ∈ ball (rootState p) r, ContDiffAt ℝ ∞ (composeX p p.R.f 0) x
  bound : ∀ x ∈ ball (rootState p) r, ∀ y ∈ ball (rootState p) r, ∀ s ∈ Icc (-p.h) p.h,
    ‖lower p s (rootLoad p x - rootLoad p y)‖ ≤
      rootGap p * ‖lower p s (x.fst-y.fst)‖ +
      (rootGap p + |qb p|) * ‖lower p s (x.snd-y.snd)‖

theorem Sections.rootGap_pos (hs : Sections p) : 0 < rootGap p := by
  unfold rootGap; linarith [hs.2.2.2.2.1]

theorem rootState_near {A V : ℝ} (hh : 1/2 < p.h) (hL : 0 < p.L)
    (ha : AlgebraBound p K) (hb : 0 < p.b) (hA : |ub p| < A) (hV : p.b < V) :
    ∀ᶠ y in 𝓝 (rootState p), PhysicalBox p A V y := by
  have hx : ∀ᶠ y in 𝓝 (rootState p), |ub p| + K*‖y.fst - flat (ub p)‖ < A :=
    ((continuousAt_const.add ((fastCL.continuous.continuousAt.sub
      continuousAt_const).norm.const_mul K)) : ContinuousAt
        (fun y : E => |ub p| + K*‖y.fst - flat (ub p)‖) _).eventually
          (gt_mem_nhds (by simpa [rootState] using hA))
  have hy : ∀ᶠ y in 𝓝 (rootState p), |p.b| + K*‖y.snd - flat p.b‖ < V :=
    ((continuousAt_const.add ((slowCL.continuous.continuousAt.sub
      continuousAt_const).norm.const_mul K)) : ContinuousAt
        (fun y : E => |p.b| + K*‖y.snd - flat p.b‖) _).eventually
          (gt_mem_nhds (by simpa [rootState,abs_of_pos hb] using hV))
  filter_upwards [hx,hy] with y h₁ h₂
  have hi := physical_flat hh hL ha h₁.le h₂.le
  rwa [add_sub_cancel,add_sub_cancel] at hi

theorem Sections.root_patch (hs : Sections p) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (ha : AlgebraBound p K) : ∃ r, RootPatch p r := by
  obtain ⟨A,V,L,b,h⟩ := hs.sectionBox
  obtain ⟨A',ha₀,ha'⟩ := exists_between ((le_max_left _ _).trans_lt h.upper)
  obtain ⟨V',hv₀,hv'⟩ := exists_between h.vertical
  obtain ⟨R,he⟩ := h.extend ((abs_nonneg _).trans_lt ha₀) ha' (hs.1.trans hv₀) hv'
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp (rootState_near hh hL ha hs.1 ha₀ hv₀)
  obtain ⟨a,ha₁,ht⟩ := composeX_linearize hh hL ha he.fast (rootState p) 0 hs.rootGap_pos
  have ht' : EqOn (composeX p p.R.f 0) (composeX p R.f 0) (ball (rootState p) r) :=
    fun _ hx => congrArg pack (he.modes (hi hx)).1
  have hr' := min_le_left r a
  have ht₀ := ball_subset_ball hr' (x := rootState p)
  refine ⟨min r a,hh,hL,hs,lt_min hr ha₁,
    fun x hx => he.regular (hi (ht₀ hx)) hh hL ha h ha'.le hv'.le,fun x hx => ?_,
    fun x hx y hy s hs' => ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_
      (show composeX p p.R.f 0 =ᶠ[𝓝 x] composeX p R.f 0 from
        ht'.eventuallyEq_of_mem (isOpen_ball.mem_nhds (ht₀ hx)))
    exact composeX_global_smooth hh hL ha he.fast 0 x
  · have hp := h.original (ha₀.trans ha').le (by rw [abs_of_pos hs.1]; exact (hv₀.trans hv').le)
    obtain ⟨hu,hv⟩ := h.partials he ha₀ (by rw [abs_of_pos hs.1]; exact hv₀) ha'.le hv'.le
    have h₁ : partialScalar R.f eU (ub p,p.b,0) = pb p :=
      hu.trans (hasDerivAt_fast_u hp.1).deriv.symm
    have h₂ : partialScalar R.f eV (ub p,p.b,0) = qb p :=
      hv.trans (hasDerivAt_fast_v hp.1).deriv.symm
    have h₃ := ht _ (ball_subset_ball (min_le_right _ _) hx) _
      (ball_subset_ball (min_le_right _ _) hy) s hs'
    rw [rootState,compositionD_flat hh hL,h₁,h₂,fast_sub,slow_sub,← ht' (ht₀ hx),
      ← ht' (ht₀ hy),← sub_sub,smul_sub,← sub_sub_sub_comm] at h₃
    have h₄ := norm_add_le
      (lower p s (rootLoad p x - rootLoad p y - qb p • (x.snd-y.snd)))
      (lower p s (qb p • (x.snd-y.snd)))
    rw [← lower_add p hs'.2,sub_add_cancel,lower_smul hs'.2,norm_smul,Real.norm_eq_abs] at h₄
    rw [add_mul,← add_assoc]
    exact h₄.trans (add_le_add_left h₃ _)

end FoldManifolds

