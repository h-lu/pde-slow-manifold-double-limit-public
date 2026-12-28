module
public import Solution.FixedChart.Launch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first positive crossing at fixed sections and an unchanged rank exponent
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : FoldManifolds.E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H H₀ T : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ U c₀ : ℝ}
variable {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw} {E C₀ : ℝ}

namespace PricedCharts
variable (q : PricedCharts p l K b C M H₀ a T c δ S)
include q

theorem mean_speed (he : e ∈ Ioc 0 S.ε₀)
    (hw : w ∈ ballN n (2*p.r)) (ht : t ∈ Ioo 0 (horizon p e)) (ht' : 1 ≤ t)
    (hd : HasDerivAt (aMean ∘ lead p n e (S.m e n) w) v t) :
    v-e^10 ≤ deriv (chartMean (S.m e n).ψ w) t := by
  obtain ⟨v',hd',hv⟩ := (q.tail he n).time (Ioo_subset_Icc_self ht) hw
  have hv' := (hv ht').trans (((q.start _ he).1.small q.exponent.le
    ⟨he.1,he.2.trans q.small.2.le⟩).1)
  have hh : HasDerivAt (chartMean (S.m e n).ψ w) (v+v') t := by
    refine (hd.add hd').congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (q.recovery he n).means hs hw
  rw [hh.deriv]; linarith [(abs_le.mp hv').1]

theorem mean_cont (he : e ∈ Ioc 0 S.ε₀) (hw : w ∈ ballN n (2*p.r)) :
    ContinuousOn (chartMean (S.m e n).ψ w) (Icc 0 (horizon p e)) := by
  have hY := (q.recovery he n).lead_extended hw.2
  have h₁ : ContinuousOn (aMean ∘ lead p n e (S.m e n) w) (Icc 0 (horizon p e)) :=
    aMeanCL.continuous.comp_continuousOn hY.full_cont
  have h₂ : ContinuousOn (meanTail p n e (S.m e n) w) (Icc 0 (horizon p e)) := by
    intro t ht
    obtain ⟨_,hd,_⟩ := (q.tail he n).time ht hw
    exact hd.continuousAt.continuousWithinAt
  exact (h₁.add h₂).congr (fun _ hs => (q.recovery he n).means hs hw)

end PricedCharts

namespace CrossingControl
variable (q : CrossingControl p l K b C M A V L r H d σ c B)
  (hs : ExitRadius p r H d s)
include q hs

theorem band_traverse (hr : 3*p.r ≤ s) (hq : PricedCharts p l K b C M H₀ a T c₀ δ S)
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

theorem CrossingControl.band_traverses (q : CrossingControl p l K b C M A V L r H d σ c B)
    (hs : ExitRadius p r H d s) (hr : 3*p.r ≤ s) (hr' : launchCost p l b C*p.r ≤ s/2)
    (hq : PricedCharts p l K b C M H₀ a T c₀ δ S) (he : e ∈ Ioc 0 S.ε₀)
    (he' : e ≤ r/2) (he'' : e^10 ≤ c/2) (hb : e ≤ p.b/2) (ha : a*e ≤ s/2)
    (hz : (S.m e n).ψ (par 0 0) = pt (flat (ai p e)) (flat p.b)) :
    Traverses p n e (c/2) (S.m e n).ψ := by
  intro w hw
  have h₁ : ‖w‖ < 2*p.r := by linarith [hw.2,hq.root.radius]
  have h₂ : 0 ≤ launchCost p l b C :=
    mul_nonneg (Real.exp_pos _).le (by linarith [hq.root.lip])
  exact q.band_traverse hs hr hq he he' he'' hb hw
    (((hq.recovery he n).launch h₁ hz (hq.start _ he).2.1.2.1).trans
      (by linarith [mul_le_mul_of_nonneg_left hw.2.le h₂]))


end FoldManifolds

