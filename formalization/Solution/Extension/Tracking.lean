module
public import Solution.Extension.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tracking arbitrary nearby data up to their own true exits in the original fields
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
variable {Y Z G : Path} {τ σ c H η D₀ : ℝ} {m m' : Frame} {P₀ : ℝ → ℝ}
  {k : Critical} {d : Bounds} {S : Family} {w₀ w₁ : W} {x₀ : FoldManifolds.D}
variable {Y₀ : ℝ} {u₀ v₀ y₀ : X} {h₀ : FrozenPlan p K}

variable {l : ℕ} {β M : ℝ}

namespace RangeExtension
variable (h : RangeExtension p A V E₀ R) (hr : RangeBox p E₀)
include h hr

theorem physical_stop (he : e ∈ Ioc 0 E₀)
    (hp : PhysicalCrossing (viaReaction p R) n e D σ c r δ Y t u) : Stop p n e 0 t Y := by
  have ht := hp.exit.2.trans_le hp.test
  have hu := ht.trans (testEnd_mem hr.entry he.1).2
  refine Mild.stop hr.order hr.length he.1.le ?_ hp.first
  obtain ⟨F,hF,hg⟩ := hp.full.prefix (Ioo_subset_Icc_self hp.exit)
  refine ⟨F,hF,fun s hs => ?_⟩
  have hv := Icc_subset_Icc_right hp.exit.2.le hs
  have hb := hp.inside _ hv
  exact ((h.active hr he (observation_mem hr.order hr.entry he.1
    ⟨hs.1,hs.2.trans hu.le⟩) hb.1 hb.2 (hp.clock_eq s hv)).source_eq n _).mp (hg s hs)

theorem track (q : TrackPlan (viaReaction p R) l K β C M H)
    (hh : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, LipschitzEntrance (viaReaction p R) n e H (S.m e n))
    (hs : 0 < S.ε₀) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), Tracking p (S.narrow E) := by
  obtain ⟨s,ι,hι⟩ := q.radius
  have hj : ∀ᶠ e in 𝓝[>] (0:ℝ), H*e ≤ s/4 :=
    ((show Continuous (fun e : ℝ => H*e) by fun_prop).continuousAt (x := 0) |>.eventually
      (eventually_le_nhds (by dsimp; linarith [hι.start.1.pos]))).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [eventually_smaller (q.small.and hj),Ioc_mem_nhdsGT hs,Ioc_mem_nhdsGT hr.time.1] with E hE hE' hE₀
  refine ⟨q.total,q.total_pos,q.rate,q.rate_pos,q.exponent,q.exponent_pos,ι,
    ⟨hι.pos,by linarith [hι.area,hι.pos]⟩,ι,hι.pos,?_⟩
  intro e he n
  dsimp only [Family.narrow]
  intro w hw X₀ hu hd
  have hg := hh e ⟨he.1,he.2.trans hE'.2⟩ n
  obtain ⟨he',he''⟩ := hE e he
  obtain ⟨z,Y,t,v,v',hm⟩ := q.pair hι he' he'' hg hw hu hd
  have h₁ := hm.physical.passage
  have hs' := h.physical_stop hr (Ioc_subset_Ioc_right hE₀.2 he) h₁
  refine ⟨z,hm.early.active,t,Y,hm.initial,hs',(hg.leaves _ hm.early.active).initial,?_,?_,
    hm.exit he' hι hd⟩
  · refine hm.early.adjust.trans ?_
    have hh' : q.follow ≤ q.total := (le_max_right _ _).trans (le_max_left _ _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh' (Real.sqrt_nonneg _)) (norm_nonneg (X₀-Hgraph (S.m e n) w)))
    unfold TrackPlan.follow
    ring
  · intro r hr
    have ht := h₁.exit.2.trans hm.physical.before
    have hr' : r ∈ Icc 0 (passageEnd (viaReaction p R) q.σ e) :=
      ⟨hr.1,(le_min_iff.mp hr.2).1.trans ht.le⟩
    exact (hm.uniform he' hr').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le) (norm_nonneg _))


theorem tracking (hp : PassageFamily (viaReaction p R) K S)
    (hf : ForceJets (viaReaction p R) l K β C M)
    (hs : SectionBox p A V L b) (hz : 0 < p.r) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), Tracking p (S.narrow E) := by
  obtain ⟨H,hH,hh⟩ := hp.entrance hz
  obtain ⟨q⟩ := hf.track_plan (h.sections hr hs) h.admissible hz hH
  exact h.track hr q hh hp.selection.1.2.1.1

end RangeExtension

end FoldManifolds

