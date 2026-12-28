module
public import Solution.Traverse.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transversality at the fixed-label exit and along transported trajectories
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T h : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ U c₀ : ℝ}

namespace CrossingControl
variable (q : CrossingControl p l K b C M A V L r H d σ c B)
  (hs : ExitRadius p r H d s)
include q hs

theorem traverse (hr : 3*p.r ≤ s) (hq : EmbeddedCharts p l K b C M a T c₀ δ S)
    (he : e ∈ Ioc 0 S.ε₀) (he' : e ≤ r/2) (he'' : e^10 ≤ c/2) (hb : e ≤ p.b/2)
    (hw : w ∈ ballN n p.r) (h₀ : ‖lead p n e (S.m e n) w 0 - rootState p‖ ≤ s) :
    ∃ t, FixedExit p e (c/2) (S.m e n).ψ w t := by
  let Y := lead p n e (S.m e n) w
  let φ := chartMean (S.m e n).ψ w
  have hplan := hq.recovery he n
  have hw' : w ∈ ballN n (2*p.r) := ⟨hw.1,by linarith [hw.2,hq.root.radius]⟩
  obtain ⟨⟨hleft,hneg⟩,hwave⟩ := q.near hs h₀
  have h₁ : aMean (Y 0) < 0 := hneg.trans (neg_lt_zero.mpr hs.pos)
  have q' := q.shrink (half_pos q.positive) (half_le_self q.positive.le)
  obtain ⟨v,u,h⟩ := q'.crossing ⟨he.1,he'⟩ (hplan.lead_extended hw'.2) ⟨hleft,h₁⟩ hwave
  have hu := h.exit.1.trans h.exit.2
  have hu' := h.test.trans_lt (testEnd_mem q.jets.entry he.1).2
  have hI : Icc 0 u ⊆ Icc 0 (horizon p e) := Icc_subset_Icc_right hu'.le
  have hd (z : ℝ) (hz : z ∈ Icc 0 u) :
      ‖(S.m e n).ψ (par z w)-Y z‖ ≤ s :=
    (hplan.distance (hI hz) hw').trans (by linarith [hw.2])
  have hm z hz : |φ z - aMean (Y z)| ≤ s := (aMean_difference _ _).trans (hd z hz)
  have hneg' : φ 0 < 0 := by linarith [(abs_le.mp (hm _ (left_mem_Icc.mpr hu.le))).2]
  have hr' : p.ρ < φ u := by
    have hi : aMean (Y u) = d := h.beyond
    linarith [(abs_le.mp (hm _ (right_mem_Icc.mpr hu.le))).1,hs.right]
  obtain ⟨t,ht,hf⟩ := exists_first ((hq.mean_cont he hw').mono hI)
    (hneg'.trans q.test.sections.2.1) hr'.le hu.le
  have htu := lt_of_le_of_ne ht.2 (fun htu => by subst t; exact hr'.ne hf.2.1.symm)
  have ht' := Ioc_subset_Icc_self ht
  have hρ : p.ρ/2 ≤ aMean (Y t) := by
    have hh : φ t = p.ρ := hf.2.1
    linarith [(abs_le.mp (hm t ht')).2,hs.small]
  have hσ := (q'.signs.fast_zone he.1 h.trace h.test q'.error h₁ ht' hρ).1
  have hlate : 1 ≤ t := by
    have htime : e ≤ e*t := by unfold clock at hσ; linarith [q.signs.small.2]
    exact (one_le_of_le_mul_left₀ he.1 htime)
  have hz z hz := q.perturbed_inside hs (h.trace.size z hz) (h.wave z hz) (hd z hz)
  have hth := htu.trans hu'
  refine ⟨t,⟨ht.1,hth⟩,hneg',hf,?_,?_,fun z ht₁ => (hz z (Icc_subset_Icc_right ht.2 ht₁)).2⟩
  · have hv := hq.mean_speed he hw' ⟨ht.1,hth⟩ hlate
      (h.full.aMean_derivative ⟨ht.1,htu⟩)
    exact le_trans (by linarith [h.speed t ht' hρ]) hv
  · have hv := clock_on_test q.jets.entry he.1 (Icc_subset_Icc_right h.test ht')
    have hstep : t ∈ stepInterval p e := wide_step (hplan.point (hI ht') hw'.2).1
    exact (half_le_self q.signs.pos.le).trans (q.speed
      ⟨he.1,he'.trans (half_le_self q.positive.le)⟩ hstep hf.2.1
      (hplan.observed (x := par t w) ⟨hI ht',hw'⟩).1 hv hσ (hz _ ht').1 (hz _ ht').2)

end CrossingControl

end FoldManifolds
