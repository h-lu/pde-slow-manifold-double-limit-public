module
public import Solution.Budgeted.Eligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual trial and comparison inequalities on the fixed chart family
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

theorem base_band_choice (hs : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      CostBand {p with r := ρ} l b C M H C₀ C₁ η e)
    (h : CutDomain p l K b C) (hB : 1 ≤ p.B) (hM : 0 < H)
    (hsec : Sections p) (hr : Admissible p.R) (hm : SectionMargins p K) :
    ∃ q : ChartPlan p C₁, q.enlargement K := by
  obtain ⟨ρ,hρ⟩ := hs.exists
  obtain ⟨q,he⟩ := band_choice hρ (h.resize ρ) hB hM hsec hr hm
  refine ⟨⟨q.E,q.c,q.M,q.R,q.ρ,q.A,q.endA,q.endL,q.small,q.cpos,q.mpos,q.inside,q.larger,
    fun e h => ?_,q.separation,q.charts,q.through⟩,he⟩
  have ha := q.anchor e h
  exact ⟨ha.prepared,ha.larger,ha.hit,ha.early,ha.range⟩

theorem ChartPlan.tested (q : ChartPlan p C₁)
    (h : ForceJets p l K b C M) (hs : Sections p) (hb : 1 ≤ p.B)
    (hC : 0 < C₁) (hη : 0 < η)
    (hf : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      CostBand {p with r := ρ} l b C M H C₀ C₁ η e) :
    ∃ δ > 0, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E, ∀ κ : ℕ → Critical,
      (∀ n, EntranceData {p with r := ρ} n (κ n)) → ∀ raw E', E' ∈ Ioc 0 E →
      TestedCharts {p with r := ρ} l K b C M H q.c q.M C₀ δ (q.family ρ E' κ raw) := by
  obtain ⟨δ,hδ,hd⟩ := hs.root_domain h.order h.length h.alg
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), rootLip p * (2*r) ≤ η :=
    ((show Continuous (fun r : ℝ => rootLip p * (2*r)) by fun_prop).continuousAt (x := 0)
      |>.eventually (eventually_le_nhds (by simpa using hη))).filter_mono nhdsWithin_le_nhds
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd,hf,ht] with ρ hr hu hη'
  let a := {p with r := ρ}
  have ha : ForceJets a l K b C M := h.resize ρ
  obtain ⟨E,hE,hg⟩ := short_parameter (hu.and ((ha.start_gate le_rfl δ).and
    ((seed_gap a h.order h.length hb (forceLip a l b C)).and
      (Ioc_mem_nhdsGT q.small.1 : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 q.E))))
  refine ⟨E,⟨hE.1,(hg E ⟨hE.1,le_rfl⟩).2.2.2.2⟩,fun κ hk raw E' he => ?_⟩
  let S := q.family ρ E' κ raw
  have hg' (e) (h₁ : e ∈ Ioc 0 S.ε₀) := hg e ⟨h₁.1,h₁.2.trans he.2⟩
  have hb' (e) (h₁ : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
      BuiltChart a n e (Real.exp (C₁/e)) q.M (κ n) (q.A e) (S.m e n) ∧
      RegularStart a n e (q.A e) (κ n) (S.m e n) :=
    (q.charts e (hg' e h₁).2.2.2 ρ n _ (hk n)).extend h.order h.entry h₁.1
  have hp (e) (h₁ : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
      BandPlan a l n K b C M e H (bandSize C₁ e) (Real.exp (mixedExponent a l b C/e)) S := by
    obtain ⟨g,gs,_,hv⟩ := hg' e h₁
    have hx := q.anchor _ hv
    have hl : past p e ≤ q.endL e :=
      (past_bounds p h.order e).2.le.trans (hx.prepared.2.2.2.2.1.trans hx.larger.1).le
    have hi : |q.A e (past p e)| ≤ p.d :=
      (hx.range _ (left_mem_Icc.mpr hl)).1.le.trans q.inside.2.le
    have hw := (q.charts e hv ρ n _ (hk n)).construction.1
    exact ⟨ha,g.chain,(Real.exp_pos _).le,RegularStart.bounds (S := S)
      (fun i => (hb' _ h₁ i).2) hk hr ha gs g.chain.small hi n,
      g.chain.wideSteps ha (f := initFrame a n e (q.A e) (κ n)) hw⟩
  refine ⟨⟨he.1,he.2.trans_lt hE.2⟩,q.cpos,q.mpos,hC,ha,hr,hk,fun e he => (hg' _ he).2.2.1,
    fun e he => ⟨(hg' _ he).1.separation,(q.anchor e (hg' _ he).2.2.2).prepared,hb' _ he⟩,
    hp,fun e he => (hg' _ he).1.space,fun e he n hn m hnm => ?_⟩
  have hh := (q.anchor e (hg' _ he).2.2.2).prepared.test_orbit
  have hy (i) (hi : 0 < i) :=
    (hp e he i).trial (hb' e he i).1.construction hr (hk i) hi hη'
  exact (hg' _ he).1.tests (S.A e) hh.1 hh.2 n hn _ (hy _ hn) m hnm _ (hy _ (hn.trans_le hnm))

end FoldManifolds

