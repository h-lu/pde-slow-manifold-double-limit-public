module
public import Solution.Threshold.Sequences
public import Solution.Window.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-radius sufficiency and exclusion of all positive subcritical limits
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {S : Family} {C C₀ h b ρ B R : ℝ} {K : Set Reaction} {l : ℕ}
  {P₀ : Reaction → Data} {T : Reaction → Family} {e : ℕ → ℝ} {N : ℕ → ℕ} {i : Test}

theorem Realizes.positive (hr : Realizes p C C₀ S) : 0 < S.ε₀ :=
  hr.2.1.1.1.1.2.1.1

theorem Realizes.scores (hr : Realizes p C C₀ S) : ScoreBounds p S :=
  hr.2.1.2.2.1

theorem Available.signs (h : Available p) : 0 < p.b ∧ 0 < p.ρ ∧ 1 ≤ p.B := by
  obtain ⟨_,_,_,_,_,hs,_,hf⟩ := h
  exact ⟨hs.1,hs.2.1,hf.1⟩

theorem Shared.with_radius (hp : Shared h b ρ B K P₀) (r : Reaction → ℝ) :
    Shared h b ρ B K (fun F => {P₀ F with r := r F}) := by
  exact fun F hF => hp F hF

theorem Shared.strict (hp : Shared h b ρ B K P₀) {F G : Reaction} (hF : F ∈ K) (hG : G ∈ K)
    (hr : StrictRank (P₀ F) e N (P₀ F).b) : StrictRank (P₀ G) e N (P₀ G).b := by
  obtain ⟨_,h₁,h₂,h₃,_,h₄⟩ := hp F hF
  obtain ⟨_,h₁',h₂',h₃',_,h₄'⟩ := hp G hG
  exact hr.shared (h₁'.trans h₁.symm) (h₂'.trans h₂.symm)
    (h₄'.trans h₄.symm) (h₃'.trans h₃.symm)

theorem Sufficient.resolves (h : Sufficient p S) (hS : 0 < S.ε₀) (hb : ScoreBounds p S)
    (hR : R ∈ Ioc 0 (p.r/4)) (hj : Joint e N)
    (hr : StrictRank p e N (theta S R) ∨ (p.R.g = 0 ∧ Above (ratio p e N) 0))
    (i : Test) : Resolves p S i e N R := by
  obtain ⟨_,_,hs⟩ := h
  refine squeeze_zero' (Eventually.of_forall fun _ => allLevels_nonneg _ _ _ _ _ _)
    ?_ ((hs _ hR).2 _ _ hj hr)
  exact (hj.small hS).mono fun _ he => hb.levels_le_sum he hR.2

/-- Choose a positive radius only after the rank margin and the member of the
class are known. The same radius then works for both tests. -/
theorem Sufficient.strict (h : Sufficient p S) (hS : 0 < S.ε₀) (hb : ScoreBounds p S)
    (hp : 0 < p.r) (hj : Joint e N) (hr : StrictRank p e N p.b) :
    ∃ r ∈ Ioc 0 (p.r/4), ∀ i, Resolves p S i e N r := by
  obtain ⟨C,hC,hs⟩ := h
  obtain ⟨δ,hδ,h'⟩ := hr
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, C*r^2 < δ/2 :=
    ((show ContinuousAt (fun r => C*r^2) (0:ℝ) by fun_prop).eventually_lt
      continuousAt_const (show C*0^2 < δ/2 by simpa using half_pos hδ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,h₂⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 (p.r/4) from
    Ioc_mem_nhdsGT (by positivity)).and h₁).exists
  have hd := (abs_le.mp (hs r hr).1).2
  have hm : StrictRank p e N (theta S r) :=
    ⟨δ/2,half_pos hδ,h'.mono fun _ hx => le_trans (by linarith) hx⟩
  exact ⟨r,hr, Sufficient.resolves ⟨C,hC,hs⟩ hS hb hr hj (.inl hm)⟩

theorem strict_implies_resolution {C₀ : Reaction → ℝ} (hK : Rich l K) (hp : Shared h b ρ B K P₀)
    (hr : ∀ F ∈ K, 0 < (P₀ F).r)
    (ht : ∀ F ∈ K, Realizes (P₀ F) C (C₀ F) (T F))
    (hj : Joint e N) (hs : StrictRank (P₀ (quadratic 2)) e N (P₀ (quadratic 2)).b) :
    ∀ F ∈ K, ∃ r ∈ Ioc 0 ((P₀ F).r/4), ∀ i, Resolves (P₀ F) (T F) i e N r := by
  intro F hF
  have hf := ht F hF
  exact hf.2.2.1.strict hf.positive hf.scores (hr F hF) hj (hp.strict hK.models.2 hF hs)

theorem positive_boundary_failure {C₀ : Reaction → ℝ} (hK : Rich l K)
    (hp : Shared h b ρ B K P₀) (hρ : 0 < ρ) (ht : ∀ F ∈ K, Realizes (P₀ F) C (C₀ F) (T F))
    (hb : Boundary K P₀ T) (hj : Joint e N) {d : ℝ} (hd : 0 < d)
    (hd' : (2*(P₀ (quadratic 2)).h+2)*d ≤ (P₀ (quadratic 2)).b)
    (hlim : Tendsto (ratio (P₀ (quadratic 2)) e N) atTop (𝓝 d)) (i : Test) :
    ¬∀ F ∈ K, ∃ R ∈ Ioc 0 ((P₀ F).r/4), Resolves (P₀ F) (T F) i e N R := by
  intro hall
  obtain ⟨φ,hφ,F,hF,_,r,hr,hw⟩ := hb e N hj d hd hlim
  obtain ⟨R,hR,hres⟩ := hall F hF
  have hf := ht F hF
  have hsmall : min R r ∈ Ioc 0 r := ⟨lt_min hR.1 hr.1,min_le_right _ _⟩
  obtain ⟨hθ,hs⟩ := hw _ hsmall
  obtain ⟨hgap,hrel⟩ := hs (hd'.trans_lt hθ)
  have ha : (P₀ (quadratic 2)).ρ ∈ Icc 0 (P₀ F).ρ := by
    rw [(hp _ hK.models.2).2.2.2.2.1,(hp F hF).2.2.2.2.1]
    exact right_mem_Icc.mpr hρ.le
  have ht₀ := (hres.subseq hφ).level (hj.subseq hφ) hf.positive hf.scores hR.2 (min_le_left R r) ha
  cases i with
  | gap => exact one_ne_zero (tendsto_nhds_unique hgap ht₀)
  | relative => exact hrel.not_zero ht₀


/-- If resolution holds on a ball for each pair, a failure of the strict
condition must occur along a subsequence with ratio tending to zero. -/
theorem resolution_strict_or_zero {C₀ : Reaction → ℝ} (hK : Rich l K)
    (hp : Shared h b ρ B K P₀) (hh : 1/2 < h) (hρ : 0 < ρ)
    (ht : ∀ F ∈ K, Realizes (P₀ F) C (C₀ F) (T F))
    (hb : Boundary K P₀ T) (hj : Joint e N)
    (hall : ∀ F ∈ K, ∃ R ∈ Ioc 0 ((P₀ F).r/4), Resolves (P₀ F) (T F) i e N R) :
    StrictRank (P₀ (quadratic 2)) e N (P₀ (quadratic 2)).b ∨
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ratio (P₀ (quadratic 2)) (e ∘ φ) (N ∘ φ)) atTop (𝓝 0) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have h' : 1/2 < (P₀ (quadratic 2)).h := hh.trans_eq (hp _ hK.models.2).2.1.symm
  obtain ⟨d,hd,hd',φ,hφ,hlim⟩ := subsequence_of_not_strict h' hn
  rcases hd.eq_or_lt with h₀ | h₀
  · exact ⟨φ,hφ,h₀.symm ▸ hlim⟩
  · exfalso
    apply positive_boundary_failure hK hp hρ ht hb (hj.subseq hφ) h₀ hd' hlim i
    intro F hF
    obtain ⟨R,hR,hr⟩ := hall F hF
    exact ⟨R,hR,hr.subseq hφ⟩

/-- The full equivalence on all sequences with positive lower rank ratio.
The condition permits an infinite lower limit. -/
theorem criterion_above_zero {C₀ : Reaction → ℝ} (hK : Rich l K)
    (hp : Shared h b ρ B K P₀) (hh : 1/2 < h) (hρ : 0 < ρ)
    (hr : ∀ F ∈ K, 0 < (P₀ F).r) (ht : ∀ F ∈ K, Realizes (P₀ F) C (C₀ F) (T F))
    (hb : Boundary K P₀ T) (hj : Joint e N)
    (ha : Above (ratio (P₀ (quadratic 2)) e N) 0) (i : Test) :
    (∀ F ∈ K, ∃ R ∈ Ioc 0 ((P₀ F).r/4), Resolves (P₀ F) (T F) i e N R) ↔
      StrictRank (P₀ (quadratic 2)) e N (P₀ (quadratic 2)).b := by
  constructor
  · intro hall
    rcases resolution_strict_or_zero hK hp hh hρ ht hb hj hall with h|⟨φ,hφ,h₀⟩
    · exact h
    · obtain ⟨δ,hδ,hj'⟩ := ha
      exact False.elim ((not_le.mpr (lt_add_of_pos_right _ hδ))
        (ge_of_tendsto h₀ (hφ.tendsto_atTop.eventually hj')))
  · intro hs F hF
    obtain ⟨r,h₁,h₂⟩ := strict_implies_resolution hK hp hr ht hj hs F hF
    exact ⟨r,h₁,h₂ i⟩

end FoldManifolds

