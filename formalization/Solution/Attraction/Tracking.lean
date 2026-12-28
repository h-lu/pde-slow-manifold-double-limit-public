module
public import Solution.Attraction.Exit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tracking for every sufficiently short positive parameter interval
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

def Family.narrow (S : Family) (E : ℝ) := {S with ε₀ := E}

theorem Family.narrow_narrow (S : Family) (E F : ℝ) : (S.narrow E).narrow F = S.narrow F := rfl

theorem eventually_smaller {P : ℝ → Prop} (h : ∀ᶠ e in 𝓝[>] (0:ℝ), P e) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), ∀ e ∈ Ioc 0 E, P e := by
  obtain ⟨a,ha,hh⟩ := (nhdsGT_basis _).eventually_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT ha] with E hE e he
  exact hh ⟨he.1,he.2.trans_lt hE.2⟩

theorem TrackPlan.tracking (q : TrackPlan p l K b C M H)
    (hh : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, LipschitzEntrance p n e H (S.m e n))
    (hs : 0 < S.ε₀) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), Tracking p (S.narrow E) := by
  obtain ⟨s,ι,hι⟩ := q.radius
  have hj : ∀ᶠ e in 𝓝[>] (0:ℝ), H*e ≤ s/4 :=
    ((show Continuous (fun e : ℝ => H*e) by fun_prop).continuousAt (x := 0) |>.eventually
      (eventually_le_nhds (by dsimp; linarith [hι.start.1.pos]))).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [eventually_smaller (q.small.and hj),Ioc_mem_nhdsGT hs] with E hE hE'
  refine ⟨q.total,q.total_pos,q.rate,q.rate_pos,q.exponent,q.exponent_pos,ι,
    ⟨hι.pos,by linarith [hι.area,hι.pos]⟩,ι,hι.pos,?_⟩
  intro e he n
  dsimp only [Family.narrow]
  intro w hw X₀ hu hd
  have hg := hh e ⟨he.1,he.2.trans hE'.2⟩ n
  obtain ⟨he',he''⟩ := hE e he
  obtain ⟨z,Y,t,v,v',h⟩ := q.pair hι he' he'' hg hw hu hd
  have h₁ := h.physical.passage
  have hf := q.adjust.force
  have hs' := (h₁.full.prefix (Ioo_subset_Icc_self h₁.exit)).stop hf.order hf.length he.1.le h₁.first
  refine ⟨z,h.early.active,t,Y,h.initial,hs',(hg.leaves _ h.early.active).initial,?_,?_,
    h.exit he' hι hd⟩
  · refine h.early.adjust.trans ?_
    have hh' : q.follow ≤ q.total := (le_max_right _ _).trans (le_max_left _ _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh' (Real.sqrt_nonneg _)) (norm_nonneg (X₀-Hgraph (S.m e n) w)))
    unfold TrackPlan.follow
    ring
  · intro r hr
    have ht := h₁.exit.2.trans h.physical.before
    have hr' : r ∈ Icc 0 (passageEnd p q.σ e) :=
      ⟨hr.1,(le_min_iff.mp hr.2).1.trans ht.le⟩
    exact (h.uniform he' hr').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le) (norm_nonneg _))

theorem PassageFamily.tracking (h : PassageFamily p K S) (hf : ForceJets p l K b C M)
    (hs : Sections p) (hr : Admissible p.R) (hp : 0 < p.r) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), Tracking p (S.narrow E) := by
  obtain ⟨H,hH,hh⟩ := h.entrance hp
  obtain ⟨q⟩ := hf.track_plan hs hr hp hH
  exact q.tracking hh h.selection.1.2.1.1

end FoldManifolds
