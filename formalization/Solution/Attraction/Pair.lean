module
public import Solution.Attraction.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entry adjustment for unrestricted retained data near the graph
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}
variable {w z : W} {X₀ : X} {S : Family} {m : Frame} {ι θ T₀ : ℝ}

theorem LipschitzEntrance.near_root (h : LipschitzEntrance p n e H m)
    (hw : w ∈ ballN n (p.r/2)) (u : X) :
    ‖pt u (atBase p w)-rootState p‖ ≤ ‖u-Hgraph m w‖+(H+1)*‖w‖+H*e := by
  have hi := h.lip w hw 0 (zero_mem_ballN _ (half_pos h.radius))
  rw [sub_zero] at hi
  rw [rootState,pt_sub,atBase,vOf,add_sub_cancel_left]
  refine (pair_norm_le _).trans ?_
  rw [pt_fst,pt_snd,norm_ext]
  linarith only [hi,h.origin,norm_sub_le_norm_sub_add_norm_sub u (Hgraph m w) (flat (ub p)),
    norm_sub_le_norm_sub_add_norm_sub (Hgraph m w) (Hgraph m 0) (flat (ub p))]

namespace TrackPlan
variable (q : TrackPlan p l K b C M H)

structure Radius (s ι : ℝ) : Prop where
  start : q.startRadius s
  pos : 0 < ι
  area : ι ≤ p.r/4
  deficit : ι ≤ q.a/q.L*q.R
  center : (H+2)*ι ≤ s/4
  close : 2*(q.L/q.a)*ι < min (s/2) (p.ρ/2)

theorem radius : ∃ s ι, q.Radius s ι := by
  obtain ⟨s,hs⟩ := q.start
  have h₁ := hs.1.pos
  have hp := q.adjust.radius
  have hr : 0 < p.r/4 := hp.trans_le q.adjust.graph
  have he : 0 < q.a/q.L*q.R := mul_pos (div_pos q.band.stable q.crossing.test.rate) hp
  have h₂ : ∀ᶠ ι in 𝓝[>] (0:ℝ), (H+2)*ι ≤ s/4 :=
    ((show Continuous (fun ι : ℝ => (H+2)*ι) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simp; positivity))).filter_mono
        nhdsWithin_le_nhds
  have hh := lt_min (half_pos h₁) (half_pos q.band.sections.2.1)
  have h₃ : ∀ᶠ ι in 𝓝[>] (0:ℝ), 2*(q.L/q.a)*ι < min (s/2) (p.ρ/2) :=
    ((show Continuous (fun ι : ℝ => 2*(q.L/q.a)*ι) by fun_prop).continuousAt
      (x := 0) |>.eventually (gt_mem_nhds (by simpa using hh))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ι,h₄,h₅,h₆,h₇⟩ := (h₂.and (h₃.and ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT hr)).and (eventually_mem_set.mpr (Ioc_mem_nhdsGT he))))).exists
  exact ⟨s,ι,hs,h₆.1,h₆.2,h₇.2,h₄,h₅⟩

structure Match (n : ℕ) (e : ℝ) (m : Frame) (w : W) (u : X) (z : W)
    (Y : Path) (t v v' : ℝ) : Prop where
  initial : Y 0 = pt u (atBase p w)
  early : EarlyMatch p n e q.a q.L q.costN (stableEnd p q.σ e) m Y w u z
  physical : q.Goes n e Y t v
  leaf : q.Goes n e (FoldManifolds.leaf m z) (leafEnd m z) v'

theorem pair (hι : q.Radius s ι) (he : q.Small e) (hh : H*e ≤ s/4)
    (hg : LipschitzEntrance p n e H m) (hw : w ∈ ballN n ι) (hu : P n X₀ = X₀)
    (hd : ‖X₀-Hgraph m w‖ ≤ ι) :
    ∃ z Y t v v', q.Match n e m w X₀ z Y t v v' := by
  obtain ⟨α,hα⟩ := he.2.2.2.2
  have hw' : w ∈ ballN n (p.r/4) := ⟨hw.1,hw.2.trans_le hι.area⟩
  have hw'' : w ∈ ballN n (p.r/2) := ⟨hw.1,by linarith [hw'.2,hg.radius]⟩
  have hforce := q.adjust.force.toCutDomain
  obtain ⟨Y,hy,hY⟩ := hforce.from_entry hα.parameter hw.1 hu
  have hi : ‖Y 0-rootState p‖ ≤ s/2 := by
    rw [hy]
    refine (hg.near_root hw'' X₀).trans ?_
    linarith only [hd,hι.center,hh,mul_le_mul_of_nonneg_left hw.2.le
      (show 0 ≤ H+1 by linarith [hg.pos])]
  obtain ⟨t,u,hp⟩ := q.goes hι.start he hY (hi.trans (half_le_self hι.start.1.pos.le))
  have h₀ := q.band.stable_pos he.1.1
  have hT := hp.after.le.trans (hp.passage.exit.2.le.trans
    (hp.passage.test.trans (testEnd_mem hforce.entry he.1.1).2.le))
  obtain ⟨z,hz⟩ := hα.match_orbit ((Icc_subset_Icc_right hT).trans
    (hforce.horizon_steps he.1.1)) hT (hY.restrict le_rfl h₀.le hT) hp.stable
    hg hw' hu hy (hd.trans hι.deficit)
  have hl := hg.leaves z hz.active
  have hh' := hz.bound 0 (left_mem_Icc.mpr h₀.le)
  rw [mul_zero,Real.exp_zero,mul_one,norm_sub_rev,← mul_assoc] at hh'
  have hsmall : ‖leaf m z 0-rootState p‖ ≤ s := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Y 0) _).trans ?_
    have hpos : 0 < 2*(q.L/q.a) :=
      mul_pos (by norm_num) (div_pos q.crossing.test.rate q.band.stable)
    linarith only [hi,hh',mul_le_mul_of_nonneg_left hd hpos.le,(lt_min_iff.mp hι.close).1]
  obtain ⟨t',v,hv⟩ := q.goes hι.start he hl.extended hsmall
  have heq := hv.passage.first.unique hl.actual.2
  subst t'
  exact ⟨z,Y,t,u,v,hy,hz,hp,hv⟩

end TrackPlan

end FoldManifolds

