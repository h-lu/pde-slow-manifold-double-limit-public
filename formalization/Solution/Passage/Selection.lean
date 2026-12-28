module
public import Solution.Passage.Margins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single scalar choice at every fluctuation radius and rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {C : ℝ}

theorem short_parameter {P : ℝ → Prop} (h : ∀ᶠ e in 𝓝[>] (0:ℝ), P e) :
    ∃ E ∈ Ioo (0:ℝ) (1/16), ∀ e ∈ Ioc 0 E, P e := by
  obtain ⟨a,ha,h'⟩ := (nhdsGT_basis _).eventually_iff.mp h
  obtain ⟨E,hE,hE'⟩ := exists_between (lt_min ha (by norm_num : (0:ℝ) < 1/16))
  exact ⟨E,⟨hE,(lt_min_iff.mp hE').2⟩,fun _ he =>
    h' ⟨he.1,he.2.trans_lt (lt_min_iff.mp hE').1⟩⟩

theorem Sections.scalar_choice (hs : Sections p) (hr : Admissible p.R)
    (hh : 1/2 < p.h) (hB : 1 ≤ p.B) (hC : 0 < C) (hm : SectionMargins p C) :
    ∃ E ∈ Ioo (0:ℝ) (1/16), ∃ c > 0, ∃ R ∈ Ioo (max |ub p| p.ρ) p.d, ∃ r ∈ Ioo p.ρ R,
      ∃ y : ℝ → ℝ → ℝ, ∃ u t : ℝ → ℝ,
        (∀ e ∈ Ioc 0 E, PreparedPassage p e (past p e) c r R (y e) (u e) (t e)) ∧
        (p.R.f = (quadratic 2).f → ∀ S : Family, S.ε₀ ≤ E → S.A = y → S.endA = u →
          ∀ r' : ℝ, Enlarged {p with r := r'} C S) := by
  obtain ⟨R,hR,c,hc,r,hr',δ,hδ,hs'⟩ := hs.passages_margin hr hh hB hC hm
  obtain ⟨E,hE,hp⟩ := short_parameter hs'
  choose! y u t ht using hp
  refine ⟨E,hE,c,hc,R,hR,r,hr',y,u,t,fun e he => (ht e he).1,?_⟩
  intro hf S hS hA hu r'
  refine ⟨r,hr'.1,δ,hδ,fun e he => ?_⟩
  obtain ⟨hy,hm'⟩ := ht e ⟨he.1,he.2.trans hS⟩
  rw [hA,hu]
  exact ⟨t e,hy.larger,hy.hit,hm' hf⟩


end FoldManifolds

