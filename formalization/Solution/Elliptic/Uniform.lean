module
public import Solution.Elliptic.Entrance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform entrance estimates in every observation order
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

structure RootDomain (p : Data) (δ : ℝ) : Prop extends RootPatch p δ where
  radius : 0 < p.r
  room : (rootLip p + 1) * (2*p.r) < δ / 2
  force : ∀ x ∈ ball (rootState p) δ, ‖composeX p p.R.f 0 x‖ ≤ 1

theorem Sections.root_domain (hs : Sections p) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (ha : AlgebraBound p K) :
    ∃ δ > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), RootDomain {p with r := r} δ := by
  obtain ⟨a,h⟩ := hs.root_patch hh hL ha
  have he : ‖composeX p p.R.f 0 (rootState p)‖ < 1 := by
    rw [rootState,composeX_flat hh hL,hs.base.2,flat_zero,norm_zero]
    exact zero_lt_one
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((h.smooth _ (mem_ball_self h.pos)).continuousAt.norm.eventually (gt_mem_nhds he))
  have hδ := lt_min hr h.pos
  refine ⟨min r a,hδ,?_⟩
  have ht : ContinuousAt (fun x : ℝ => (rootLip p + 1) * (2*x)) 0 := by fun_prop
  filter_upwards [self_mem_nhdsWithin,(ht.eventually (gt_mem_nhds
    (show (rootLip p + 1) * (2*0) < min r a / 2 by linarith))).filter_mono
      nhdsWithin_le_nhds] with t ht₀ ht'
  exact ⟨(h.restrict ⟨hδ,min_le_right _ _⟩).resize t,ht₀,ht',
    fun _ hx => (show ‖composeX p p.R.f 0 _‖ < 1 from
      hb (ball_subset_ball (min_le_left _ _) hx)).le⟩

theorem Subrank.ball (hn : Subrank n m) (hw : w ∈ ballN n r) : w ∈ ballN m r := by
  have he := hn.retained ((ext_clip _ _).symm.trans (congrArg ext hw.1))
  exact ⟨extLI.injective ((ext_clip m w).trans he),hw.2⟩

namespace RootDomain
variable (h : RootDomain p δ) {k' : Critical}
include h

theorem small_label (hw : w ∈ ballN n (2*p.r)) : (rootLip p + 1)*‖w‖ < δ / 2 :=
  (mul_lt_mul_of_pos_left hw.2 (by linarith [h.lip])).trans h.room

theorem inside (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r)) :
    basePair p k w ∈ ball (rootState p) δ :=
  h.entrance hg hw (h.small_label hw)

theorem magnitude (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r)) :
    ‖baseField p k w - flat (ub p)‖ ≤ rootLip p * ‖w‖ :=
  h.small hg hw (h.small_label hw)

theorem lip_order (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r))
    (hw' : w' ∈ ballN n (2*p.r)) (hs : s ∈ Icc (-p.h) p.h) :
    ‖lower p s (baseField p k w - baseField p k w')‖ ≤ rootLip p * ‖lower p s (ext (w-w'))‖ := by
  have hi := h.same_rank (hg.elliptic _ hw) (hg.elliptic _ hw')
    (h.inside hg hw) (h.inside hg hw') hs
  rw [atBase_sub] at hi
  exact hi

theorem lip_strong (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r))
    (hw' : w' ∈ ballN n (2*p.r)) :
    ‖baseField p k w - baseField p k w'‖ ≤ rootLip p * ‖w-w'‖ := by
  simpa only [lower_self,norm_ext] using h.lip_order hg hw hw'
    (s := p.h) ⟨by linarith [h.order],le_rfl⟩

theorem elliptic_tail (hg : EntranceData p m k) (hw : w ∈ ballN m (2*p.r))
    (hs : s ∈ Icc (-p.h) p.h) (hn : 0 < n) :
    ‖lower p s (baseField p k w - P n (baseField p k w))‖ ≤
      inverseScale p * (n:ℝ)^(s-p.h-2) := by
  have hi := (hg.elliptic _ hw).tail h.length hs hn
  have hl := inverseScale_pos h.length
  exact hi.trans (mul_le_of_le_one_right (by positivity) (h.force _ (h.inside hg hw)))

theorem rank (hg : EntranceData p n k) (hg' : EntranceData p m k') (hn : 0 < n)
    (hnm : Subrank n m) (hw : w ∈ ballN n (2*p.r)) (hs : s ∈ Icc (-p.h) p.h) :
    ‖lower p s (baseField p k w - baseField p k' w)‖ ≤
      2*inverseScale p * (n:ℝ)^(s-p.h-2) := by
  have hw' := hnm.ball hw
  have hi := h.compare (hg.elliptic _ hw) (hg'.elliptic _ hw') hnm
    (h.inside hg hw) (h.inside hg' hw') hs
  rw [sub_self,show lower p s 0 = 0 from (lowerCL hs.2).map_zero,
    norm_zero,mul_zero,zero_add] at hi
  rw [mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left (h.elliptic_tail hg' hw' hs hn) (by norm_num))

end RootDomain

end FoldManifolds

