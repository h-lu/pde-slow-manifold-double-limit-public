module
public import Solution.Window.Separation
public import Solution.Tangent.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subsequences, the last starting rate and strict rank margins
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p a : Data} {S : Family} {e : ℕ → ℝ} {N φ : ℕ → ℕ} {b d R R' : ℝ} {i : Test}

theorem Joint.subseq (h : Joint e N) (hφ : StrictMono φ) : Joint (e ∘ φ) (N ∘ φ) :=
  ⟨fun j => h.1 (φ j), h.2.1.comp hφ.tendsto_atTop, h.2.2.comp hφ.tendsto_atTop⟩

theorem Joint.small (h : Joint e N) (hs : 0 < S.ε₀) : ∀ᶠ j in atTop, e j ∈ Ioc 0 S.ε₀ :=
  h.2.1.eventually (Ioc_mem_nhdsGT hs)

theorem Resolves.subseq (h : Resolves p S i e N R) (hφ : StrictMono φ) :
    Resolves p S i (e ∘ φ) (N ∘ φ) R := by
  unfold Resolves at h ⊢
  exact h.comp hφ.tendsto_atTop

theorem Resolves.level (h : Resolves p S i e N R) (hj : Joint e N)
    (hs : 0 < S.ε₀) (hb : ScoreBounds p S) (hR : R ≤ p.r/4)
    (hr : R' ≤ R) {α : ℝ} (ha : α ∈ Icc 0 p.ρ) :
    Tendsto (fun j => Z S i (e j) (N j) α R') atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun j => Z_nonneg _ _ _ _ _ _) ?_ h
  filter_upwards [hj.small hs] with j he
  exact (hb.Z_mono he ha hr hR).trans (hb.Z_le_all he ha hR)

theorem ratio_nonneg (p : Data) (e : ℕ → ℝ) (N : ℕ → ℕ) (j : ℕ) :
    0 ≤ ratio p e N j := div_nonneg (Real.log_natCast_nonneg _) (μ_nonneg _ _)

theorem ratio_shared (hL : a.L = p.L) (hB : a.B = p.B) :
    ratio a e N = ratio p e N := by
  funext j
  simp only [ratio,M,μ,J,hB,hL]

theorem StrictRank.shared (h : StrictRank p e N p.b)
    (hh : a.h = p.h) (hL : a.L = p.L) (hB : a.B = p.B) (hb : a.b = p.b) :
    StrictRank a e N a.b := by
  unfold StrictRank
  rw [hh,hb,ratio_shared hL hB]
  exact h

theorem Above.not_zero {x : ℕ → ℝ} (h : Above x 0) : ¬Tendsto x atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hx⟩ := h
  intro ht
  exact (not_le.mpr (lt_add_of_pos_right (0:ℝ) hδ)) (ge_of_tendsto ht hx)

/-- Extract at the failing margin itself. The limit can be zero, and that
case is kept separate from the strictly positive boundary construction. -/
theorem subsequence_of_not_above {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (h : ¬Above x b) :
    ∃ d ∈ Icc 0 b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 d) := by
  have hp : ∀ j : ℕ, ∃ k ≥ j, x k < b + 1 / ((j:ℝ)+1) := by
    intro j
    have hn : ¬∀ᶠ k in atTop, b + 1 / ((j:ℝ)+1) ≤ x k :=
      fun he => h ⟨_,by positivity,he⟩
    obtain ⟨k,hk,hk'⟩ := frequently_atTop.mp (not_eventually.mp hn) j
    exact ⟨k,hk,lt_of_not_ge hk'⟩
  choose ψ hψ hxψ using hp
  have hψ' : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  have hmem : ∀ j, (x ∘ ψ) j ∈ Icc 0 (b+1) := by
    intro j
    have hd : 1/((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact ⟨hx _, (hxψ j).le.trans (add_le_add_right hd _)⟩
  obtain ⟨d,hd,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hmem
  have h₀ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add b).comp hφ.tendsto_atTop
  rw [add_zero] at h₀
  have h₁ : d ≤ b := le_of_tendsto_of_tendsto ht h₀ (Eventually.of_forall fun j => (hxψ (φ j)).le)
  obtain ⟨τ,hτ,hτ'⟩ := strictMono_subseq_of_tendsto_atTop (hψ'.comp hφ.tendsto_atTop)
  exact ⟨d,⟨hd.1,h₁⟩,_,hτ',ht.comp hτ.tendsto_atTop⟩

theorem subsequence_of_not_strict (hh : 1/2 < p.h) (h : ¬StrictRank p e N b) :
    ∃ d ≥ 0, (2*p.h+2)*d ≤ b ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ratio p (e ∘ φ) (N ∘ φ)) atTop (𝓝 d) := by
  have hc : 0 < 2*p.h+2 := by linarith
  obtain ⟨x,hx,φ,hφ,ht⟩ := subsequence_of_not_above
    (fun j => mul_nonneg hc.le (ratio_nonneg p e N j)) h
  refine ⟨x/(2*p.h+2),div_nonneg hx.1 hc.le,by rw [mul_div_cancel₀ _ hc.ne']; exact hx.2,φ,hφ,?_⟩
  exact (ht.div_const (2*p.h+2)).congr (fun j => mul_div_cancel_left₀ _ hc.ne')

end FoldManifolds
