module
public import Solution.Selection.Seeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common mixed construction, forward propagation and anchoring through the larger exit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n l : ℕ} {K b C C₀ M e t u Y : ℝ} {k : Critical} {d : Bounds}
  {m : Frame} {A : ℝ → ℝ}

structure BuiltChart (p : Data) (n : ℕ) (e D M : ℝ) (k : Critical)
    (A : ℝ → ℝ) (m : Frame) : Prop where
  steps : OneStep p n e D M
  construction : Construction p n e A k m
  transport : ∀ x ∈ cylinder n (horizon p e) (2*p.r), Propagates p n e m x
  remainder_est : ∀ x ∈ cylinder n (horizon p e) (2*p.r), ∀ N, J p e ≤ N →
    ∀ i ∈ Icc (-p.h) p.h, ‖obs p i (remainder p n e m N x)‖ ≤
      D*sumLoss p * (N:ℝ)^(i-p.h-deltaH p) * ‖high p e x.snd‖

theorem UniformSteps.build_charts (hs : UniformSteps p C₀ M) (h : CutDomain p l K b C)
    (hB : 0 < p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Separated p C₀ e ∧ e ∈ Ioc 0 p.b ∧
      ∀ r n k, let a := {p with r := r}
        EntranceData a n k → ∀ A, BuiltChart a n e (Real.exp (C₀/e)) M k A (chartFrame a n e A k) := by
  filter_upwards [hs,Ioc_mem_nhdsGT h.entry,(first_rate_limit h.length hB).eventually
    (eventually_ge_atTop (cutLip p l b C*M))] with e hs' he hm
  refine ⟨hs'.1,he,fun r n k => ?_⟩
  intro a hg A
  have ho := (hs'.2 r n).2.1
  have hc := (h.resize r).assemble he ho ((h.resize r).start_at he hg A)
  have hl : cutLip a l b C = cutLip p l b C := by
    unfold cutLip compositionLip compositionBound
    rw [compCost_congr (u := p) (show a.L = p.L from rfl)]
    rfl
  have hm' : cutLip a l b C*M ≤ μ a (J a e)/2 := by rw [hl]; exact hm
  exact ⟨ho,hc.withLabels,fun _ hx => (h.resize r).propagates he ho hm' hc hx,
    fun _ hx _ hN _ hi => hc.withLabels.tail_value ho h.order h.length h.entry he.1
      (Real.exp_pos _).le hx hN hi⟩

theorem PreparedPassage.anchor_chart {c r R s : ℝ}
    (hA : PreparedPassage p e (past p e) c r R A u s)
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b) (hr : 0 < p.r) (hR : R ≤ p.d)
    (hg : EntranceData p n k) (hc : Construction p n e A k m) (ht : t ∈ Icc 0 s) :
    m.ψ (par t 0) = pt (flat (A t)) (flat (clock p e t)) :=
  hc.anchor_path hg h he hr ⟨ht.1.trans ht.2,hA.larger.2.le⟩
    (fun _ hs => (hA.range _ hs).2.1) (fun _ hs => (hA.range _ hs).1.le.trans hR) ht

theorem PreparedPassage.anchor {c r R s a : ℝ} {S : Family}
    (hA : PreparedPassage p e (past p e) c r R (S.A e) (S.endA e) s)
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b) (hr : 0 < p.r) (hR : R ≤ p.d)
    (hg : EntranceData p n k) (hc : Construction p n e (S.A e) k m)
    (hp : LocalPassage p n e a m) : Anchored p S e m := by
  obtain ⟨_,_,_,hf,h₀,h₁,_⟩ := hA.prepared
  exact hp.anchor hr ⟨h₀.le,h₁.le⟩ hf (fun _ ht => hA.anchor_chart h he hr hR hg hc
    (Icc_subset_Icc_right hA.larger.1.le ht))


end FoldManifolds

