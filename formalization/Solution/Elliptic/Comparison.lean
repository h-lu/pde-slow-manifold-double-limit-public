module
public import Solution.Elliptic.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform elliptic comparison on nested ranks and identical retained inputs
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

def rootLip (p : Data) := (rootGap p + |qb p|) / rootGap p

theorem shifted_coercive (hs : s ≤ p.h) (hb : pb p < 0) (hu : ∀ j, (μ p j - pb p)*u j = v j) :
    2*rootGap p*‖lower p s u‖ ≤ ‖lower p s v‖ := by
  have hg : 0 < 2*rootGap p := by unfold rootGap; linarith
  rw [← Real.norm_of_nonneg hg.le,← norm_smul]
  refine norm_le_of_coords fun j => ?_
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lower_coord p hs,lower_coord p hs,← hu,
    abs_mul,abs_of_pos hg,abs_mul,abs_mul,abs_mul,abs_of_pos (sub_pos.mpr
      (hb.trans_le (μ_nonneg p j))),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    unfold rootGap; linarith [μ_nonneg p j]) (abs_nonneg _)) (abs_nonneg _)

theorem Elliptic.coercive (he : Elliptic p n u v) (he' : Elliptic p m u' v')
    (hnm : Subrank n m) (hs : s ≤ p.h) (hb : pb p < 0) :
    2*rootGap p*‖lower p s (u-P n u')‖ ≤
      ‖lower p s (rootLoad p (pt u v) - rootLoad p (pt u' v'))‖ := by
  have h := shifted_coercive hs hb (he.shifted_diff he' hnm)
  rw [lower_P p hs] at h
  exact h.trans (norm_P_le _ _)

namespace RootPatch
variable (h : RootPatch p r)
include h

theorem gap : 0 < rootGap p := h.sections.rootGap_pos

theorem lip : 1 ≤ rootLip p := by
  rw [rootLip,le_div_iff₀ h.gap,one_mul]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem compare (he : Elliptic p n u v) (he' : Elliptic p m u' v')
    (hnm : Subrank n m) (hx : pt u v ∈ ball (rootState p) r)
    (hy : pt u' v' ∈ ball (rootState p) r) (hs : s ∈ Icc (-p.h) p.h) :
    ‖lower p s (u-u')‖ ≤ rootLip p * ‖lower p s (v-v')‖ + 2*‖lower p s (u'-P n u')‖ := by
  have hc := (he.coercive he' hnm hs.2 h.sections.2.2.2.2.1).trans (h.bound _ hx _ hy s hs)
  simp only [pt_fst,pt_snd] at hc
  have ht := norm_sub_le (lower p s (u - P n u')) (lower p s (u' - P n u'))
  rw [← lower_sub p hs.2,sub_sub_sub_cancel_right] at ht
  apply le_of_mul_le_mul_left _ h.gap
  rw [rootLip,mul_add,← mul_assoc,mul_div_cancel₀ _ h.gap.ne']
  linarith [mul_le_mul_of_nonneg_left ht h.gap.le]

theorem same_rank (he : Elliptic p n u v) (he' : Elliptic p n u' v')
    (hx : pt u v ∈ ball (rootState p) r)
    (hy : pt u' v' ∈ ball (rootState p) r) (hs : s ∈ Icc (-p.h) p.h) :
    ‖lower p s (u-u')‖ ≤ rootLip p * ‖lower p s (v-v')‖ := by
  have hi := h.compare he he' (.refl _) hx hy hs
  rwa [show P n u' = u' from he'.2.1.1,sub_self,show lower p s 0 = 0 from
    (lowerCL hs.2).map_zero,norm_zero,mul_zero,add_zero] at hi

theorem strong (he : Elliptic p n u v) (he' : Elliptic p n u' v')
    (hx : pt u v ∈ ball (rootState p) r) (hy : pt u' v' ∈ ball (rootState p) r) :
    ‖u-u'‖ ≤ rootLip p * ‖v-v'‖ := by
  simpa only [lower_self] using h.same_rank he he' hx hy (s := p.h) ⟨by linarith [h.order],le_rfl⟩

theorem unique (he : Elliptic p n u v) (he' : Elliptic p n u' v)
    (hx : pt u v ∈ ball (rootState p) r) (hy : pt u' v ∈ ball (rootState p) r) :
    u = u' := by simpa [sub_eq_zero] using h.strong he he' hx hy

theorem base (n : ℕ) : Elliptic p n (flat (ub p)) (flat p.b) := by
  refine ⟨?_,⟨P_flat _ _,P_flat _ _⟩,h.regular _ (mem_ball_self h.pos),fun j => ?_⟩
  · have ht : (fun j => μ p j * flat (ub p) j) = (0 : ℕ → ℝ) := by
      funext j
      by_cases hj : j = 0 <;> simp [hj]
    rw [DomDelta,ht]
    exact (0 : X).property
  · rw [force,mode_flat h.order h.length,h.sections.base.2]
    by_cases hj : j = 0 <;> simp [hj]

end RootPatch

end FoldManifolds
