module
public import Solution.Scalar.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform windows before the mixed evolution estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

/-- Narrow the section window by an amount depending only on the budget.
The admissible threshold for the rank exponent is left untouched. -/
theorem section_refinement {w : Windows} (hw : Positive w) :
    ∃ w' : Windows, Positive w' ∧ ∀ p : Data, ∀ l : ℕ, 3 ≤ l →
      p.L = Real.pi → Admissible p.R → Fits p l w' → Fits p l w ∧ Sections p := by
  have hs : ∀ b C d : ℝ, ∃ u > 0, 0 < b → 0 < C → 0 < d →
      ∀ p : Data, ∀ l : ℕ, 3 ≤ l → Admissible p.R → Budget l b C p.R →
        d ≤ p.d → 1 ≤ μ p 1 → p.b ∈ Ioo 0 u → p.ρ ∈ Ioo 0 u → Sections p := by
    intro b C d
    by_cases h : 0 < b ∧ 0 < C ∧ 0 < d
    · obtain ⟨u,hu,he⟩ := uniform_sections h.1 h.2.1 h.2.2 one_pos
      exact ⟨u,hu,fun _ _ _ => he⟩
    · exact ⟨1,one_pos,fun hb hc hd => False.elim (h ⟨hb,hc,hd⟩)⟩
  choose u hu hs using hs
  let w' := {w with sectionMax := fun χ b C d => min (w.sectionMax χ b C d) (u b C d)}
  refine ⟨w',?_,?_⟩
  · intro χ hχ b hb C hc
    obtain ⟨h₁,h₂⟩ := hw χ hχ b hb C hc
    exact ⟨h₁, fun d hd => lt_min (h₂ d hd) (hu b C d)⟩
  · rintro p l hl hL ha ⟨hχ,hB,b,C,hR,hd,⟨hb,hb'⟩,⟨hρ,hρ'⟩,hm⟩
    obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
    obtain ⟨hρ₁,hρ₂⟩ := lt_min_iff.mp hρ'
    exact ⟨⟨hχ,hB,b,C,hR,hd,⟨hb,hb₁⟩,⟨hρ,hρ₁⟩,hm⟩,
      hs b C p.d hR.1 hR.2.1 hd.1 p l hl ha hR le_rfl
        (by simp [μ_pi p hL]) ⟨hb,hb₂⟩ ⟨hρ,hρ₂⟩⟩

theorem window_refinement {h C : ℝ} (hh : 1/2 < h) (hC : 1 ≤ C)
    (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a C)
    {w : Windows} (hw : Positive w) :
    ∃ w' : Windows, Positive w' ∧ ∀ p : Data, ∀ l : ℕ, 3 ≤ l → p.h = h →
      p.L = Real.pi → Admissible p.R → Fits p l w' →
        Fits p l w ∧ Sections p ∧ CutRange p ∧ SectionMargins p C := by
  obtain ⟨u,hu,hu'⟩ := small_section_margins C
  obtain ⟨w',hw',hs⟩ := section_refinement (restricted_positive hC hu hw)
  refine ⟨w',hw',fun p l hl hp hL hg hf => ?_⟩
  obtain ⟨hf',hsec⟩ := hs p l hl hL hg hf
  obtain ⟨hf'',hc,hm⟩ := restricted_fits (hh.trans_eq hp.symm)
    (Real.pi_pos.trans_eq hL.symm) (ha p hp hL) hu' hf'
  exact ⟨hf'',hsec,hc,hm⟩

/-- Nonempty simultaneous instance at every finite order at least three.
All scalar conditions and the closed range hold uniformly on the class. -/
theorem simultaneous_sections {h C : ℝ} (hh : 1/2 < h) (hC : 1 ≤ C)
    (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a C)
    {w : Windows} (hw : Positive w) (l : ℕ) (hl : 3 ≤ l) :
    ∃ b ρ B K P₀, Rich l K ∧ Shared h b ρ B K P₀ ∧ (∀ R ∈ K, Fits (P₀ R) l w ∧
      Sections (P₀ R) ∧ CutRange (P₀ R) ∧ SectionMargins (P₀ R) C) ∧
      quadratic 0 ∈ K ∧ quadratic 2 ∈ K := by
  obtain ⟨w',hw',he⟩ := window_refinement hh hC ha hw
  obtain ⟨b,ρ,B,K,P₀,hK,hp,hf,hm⟩ := simultaneous_fits h l hw'
  refine ⟨b,ρ,B,K,P₀,hK,hp,fun R hR => ?_,hm⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := hp R hR
  exact he _ _ hl h₂ h₃ (by rw [h₁]; exact hK.1 _ hR) (hf R hR)

end FoldManifolds

