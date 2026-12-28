module
public import Solution.Selection.Charts
public import Solution.Window.Representatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charts and the homogeneous orbit on one parameter interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n l : ℕ} {K b C C₀ M e t u Y : ℝ} {k : Critical} {d : Bounds}
  {m : Frame} {A : ℝ → ℝ}

structure ChartPlan (p : Data) (C₀ : ℝ) where
  E : ℝ
  c : ℝ
  M : ℝ
  R : ℝ
  ρ : ℝ
  A : ℝ → ℝ → ℝ
  endA : ℝ → ℝ
  endL : ℝ → ℝ
  small : E ∈ Ioo 0 (1/16)
  cpos : 0 < c
  mpos : 0 < M
  inside : R ∈ Ioo (max |ub p| p.ρ) p.d
  larger : ρ ∈ Ioo p.ρ R
  anchor : ∀ e ∈ Ioc 0 E, PreparedPassage p e (past p e) c ρ R (A e) (endA e) (endL e)
  separation : ∀ e ∈ Ioc 0 E, Separated p C₀ e
  charts : ∀ e ∈ Ioc 0 E, ∀ r n k, let a := {p with r := r}
    EntranceData a n k → BuiltChart a n e (Real.exp (C₀/e)) M k (A e) (chartFrame a n e (A e) k)
  through : ∀ e ∈ Ioc 0 E, ∀ r > 0, ∀ n k, let a := {p with r := r}
    EntranceData a n k → ∀ m, Construction a n e (A e) k m → ∀ t ∈ Icc 0 (endL e),
      m.ψ (par t 0) = pt (flat (A e t)) (flat (clock p e t))

theorem UniformSteps.plan (hs : UniformSteps p C₀ M) (h : CutDomain p l K b C)
    (hB : 1 ≤ p.B) (hM : 0 < M) {E c R ρ : ℝ} {A : ℝ → ℝ → ℝ} {u t : ℝ → ℝ}
    (hE : 0 < E) (hc : 0 < c) (hR : R ∈ Ioo (max |ub p| p.ρ) p.d) (hρ : ρ ∈ Ioo p.ρ R)
    (ha : ∀ e ∈ Ioc 0 E, PreparedPassage p e (past p e) c ρ R (A e) (u e) (t e)) :
    ∃ q : ChartPlan p C₀, q.E ≤ E ∧ q.A = A ∧ q.endA = u := by
  obtain ⟨T,hT,hh⟩ := short_parameter ((hs.build_charts h (one_pos.trans_le hB)).and
    (Ioc_mem_nhdsGT hE : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 E))
  have hsub (e) (he : e ∈ Ioc 0 T) := ha e (hh e he).2
  refine ⟨⟨T,c,M,R,ρ,A,u,t,hT,hc,hM,hR,hρ,hsub,fun e he => (hh e he).1.1,
    fun e he r n k hg => (hh e he).1.2.2 r n k hg (A e),?_⟩,
    (hh T ⟨hT.1,le_rfl⟩).2.2,rfl,rfl⟩
  intro e he r hr n k a hg m hm s hst
  have ht : PreparedPassage a e (past a e) c ρ R (A e) (u e) (t e) := by
    have hp := hsub e he
    exact ⟨hp.prepared,hp.larger,hp.hit,hp.early,hp.range⟩
  exact ht.anchor_chart (h.resize r) (hh e he).1.2.1 hr hR.2.le hg hm hst

theorem UniformSteps.local_plan (hs : UniformSteps p C₀ M) (h : CutDomain p l K b C)
    (hB : 1 ≤ p.B) (hM : 0 < M) (hsec : Sections p) (hr : Admissible p.R) :
    Nonempty (ChartPlan p C₀) := by
  obtain ⟨R,hR,c,hc,ρ,hρ,hh⟩ := hsec.passages hr hsec.2.2.1
  obtain ⟨E,hE,he⟩ := short_parameter (hh.and
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin))
  choose! A u t ha using fun e (he' : e ∈ Ioc 0 E) =>
    (he _ he').1 _ (past_short h.order hB he'.1)
  obtain ⟨q,_⟩ := hs.plan h hB hM hE.1 hc hR hρ ha
  exact ⟨q⟩

def ChartPlan.enlargement (q : ChartPlan p C₀) (K : ℝ) :=
  p.R.f = (quadratic 2).f → ∀ S : Family, S.ε₀ ≤ q.E → S.A = q.A → S.endA = q.endA →
    ∀ r, Enlarged {p with r := r} K S

theorem StepSupply.plan (hs : StepSupply p l K) (hB : 1 ≤ p.B)
    (hsec : Sections p) (hr : Admissible p.R) (hm : SectionMargins p K) :
    ∃ C₀ > 0, ∃ q : ChartPlan p C₀, q.enlargement K := by
  obtain ⟨b,C,h,_,C₀,h₀,M,hM,hh⟩ := hs
  obtain ⟨E,hE,c,hc,R,hR,ρ,hρ,A,u,t,ha,hq⟩ := hsec.scalar_choice hr h.order hB
    (zero_lt_one.trans_le h.alg.1) hm
  obtain ⟨q,ht,hy,hu⟩ := hh.plan h hB hM hE.1 hc hR hρ ha
  exact ⟨_,h₀,q,fun hf S he hy' hu' => hq hf S (he.trans ht) (hy'.trans hy) (hu'.trans hu)⟩


end FoldManifolds

