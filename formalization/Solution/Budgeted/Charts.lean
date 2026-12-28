module
public import Solution.Budgeted.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A chart plan at the prescribed rank scale from the band estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {C₀ C₁ η ζ E₁ c U : ℝ} {κ : ℕ → Critical} {ρ : ℝ}

theorem band_build_charts (hs : ∀ᶠ e in 𝓝[>] (0:ℝ), CostBand p l b C M H C₀ C₁ η e) (h : CutDomain p l K b C)
    (hB : 0 < p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Separated p C₁ e ∧ e ∈ Ioc 0 p.b ∧
      ∀ r n k, let a := {p with r := r}
        EntranceData a n k → ∀ A, BuiltChart a n e (Real.exp (C₁/e)) (8*H) k A (chartFrame a n e A k) := by
  filter_upwards [hs,Ioc_mem_nhdsGT h.entry,(first_rate_limit h.length hB).eventually
    (eventually_ge_atTop (cutLip p l b C*(8*H)))] with e hs' he hm
  refine ⟨hs'.separation,he,fun r n k => ?_⟩
  intro a hg A
  have ho := hs'.step n
  have hc := (h.resize r).assemble he ho ((h.resize r).start_at he hg A)
  have hl : cutLip a l b C = cutLip p l b C := by
    unfold cutLip compositionLip compositionBound
    rw [compCost_congr (u := p) (show a.L = p.L from rfl)]
    rfl
  have hm' : cutLip a l b C*(8*H) ≤ μ a (J a e)/2 := by rw [hl]; exact hm
  exact ⟨ho,hc.withLabels,fun _ hx => (h.resize r).propagates he ho hm' hc hx,
    fun _ hx _ hN _ hi => hc.withLabels.tail_value ho h.order h.length h.entry he.1
      (Real.exp_pos _).le hx hN hi⟩

theorem band_plan (hs : ∀ᶠ e in 𝓝[>] (0:ℝ), CostBand p l b C M H C₀ C₁ η e) (h : CutDomain p l K b C)
    (hB : 1 ≤ p.B) (hM : 0 < H) {E c R ρ : ℝ} {A : ℝ → ℝ → ℝ} {u t : ℝ → ℝ}
    (hE : 0 < E) (hc : 0 < c) (hR : R ∈ Ioo (max |ub p| p.ρ) p.d) (hρ : ρ ∈ Ioo p.ρ R)
    (ha : ∀ e ∈ Ioc 0 E, PreparedPassage p e (past p e) c ρ R (A e) (u e) (t e)) :
    ∃ q : ChartPlan p C₁, q.E ≤ E ∧ q.A = A ∧ q.endA = u := by
  obtain ⟨T,hT,hh⟩ := short_parameter ((band_build_charts hs h (one_pos.trans_le hB)).and
    (Ioc_mem_nhdsGT hE : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 E))
  have hsub (e) (he : e ∈ Ioc 0 T) := ha e (hh e he).2
  refine ⟨⟨T,c,8*H,R,ρ,A,u,t,hT,hc,by positivity,hR,hρ,hsub,fun e he => (hh e he).1.1,
    fun e he r n k hg => (hh e he).1.2.2 r n k hg (A e),?_⟩,
    (hh T ⟨hT.1,le_rfl⟩).2.2,rfl,rfl⟩
  intro e he r hr n k a hg m hm s hst
  have ht : PreparedPassage a e (past a e) c ρ R (A e) (u e) (t e) := by
    have hp := hsub e he
    exact ⟨hp.prepared,hp.larger,hp.hit,hp.early,hp.range⟩
  exact ht.anchor_chart (h.resize r) (hh e he).1.2.1 hr hR.2.le hg hm hst


theorem band_choice (hs : ∀ᶠ e in 𝓝[>] (0:ℝ), CostBand p l b C M H C₀ C₁ η e)
    (h : CutDomain p l K b C) (hB : 1 ≤ p.B) (hM : 0 < H)
    (hsec : Sections p) (hr : Admissible p.R) (hm : SectionMargins p K) :
    ∃ q : ChartPlan p C₁, q.enlargement K := by
  obtain ⟨E,hE,c,hc,R,hR,ρ,hρ,A,u,t,ha,hq⟩ := hsec.scalar_choice hr h.order hB
    (zero_lt_one.trans_le h.alg.1) hm
  obtain ⟨q,ht,hy,hu⟩ := band_plan hs h hB hM hE.1 hc hR hρ ha
  exact ⟨q,fun hf S he hy' hu' => hq hf S (he.trans ht) (hy'.trans hy) (hu'.trans hu)⟩

end FoldManifolds

