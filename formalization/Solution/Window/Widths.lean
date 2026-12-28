module
public import Solution.Window.Cutoff
public import Solution.Window.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive window widths, strict margins and simultaneous choices
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

/-- All four strict section inequalities are open at the pair of zero sections. -/
theorem small_section_margins (C : ℝ) :
    ∃ u > 0, ∀ p : Data, p.b ∈ Ioo 0 u → p.ρ ∈ Ioo 0 u → SectionMargins p C := by
  let γ := fun x : ℝ × ℝ => 2 * Real.sqrt (x.1 + 2*x.1^2)
  have hc : Continuous γ := by unfold γ; fun_prop
  let V := {x : ℝ × ℝ | 5*C*γ x/A₀ < 1/2} ∩
    {x | γ x*(2*(2*(5/A₀)^2+4))/(1.79*A₀) < 1} ∩
    {x | 4*C*max (γ x/2) x.2 < A₀/100} ∩
    {x | 1 + 4*x.1 < 2}
  have ho : IsOpen V := by
    unfold V
    repeat' first | apply IsOpen.inter | exact isOpen_lt (by fun_prop) (by fun_prop)
  have hz : (0 : ℝ × ℝ) ∈ V := by norm_num [V,γ,A₀]
  obtain ⟨u,hu,hu'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  refine ⟨u,hu,fun p hb hρ => ?_⟩
  have hm : (p.b,p.ρ) ∈ ball (0 : ℝ × ℝ) u := by
    rw [mem_ball_zero_iff, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb.1,
      abs_of_pos hρ.1]
    exact max_lt hb.2 hρ.2
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hu' hm
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- Budget data alone choose the two additional size requirements. -/
def restrictedWidths (C u : ℝ) (w : Windows) : Windows where
  cutMax χ b D₀ := min (w.cutMax χ b D₀) (b/(4*C))
  sectionMax χ b D₀ d := min (w.sectionMax χ b D₀ d) (min (b/4) u)
  minB := w.minB

theorem restricted_positive {C u : ℝ} (hC : 1 ≤ C) (hu : 0 < u) {w : Windows}
    (hw : Positive w) : Positive (restrictedWidths C u w) := by
  have hc := one_pos.trans_le hC
  intro χ hχ b hb D₀ hD
  obtain ⟨hd,hs⟩ := hw χ hχ b hb D₀ hD
  refine ⟨lt_min hd (by positivity), fun d h => ?_⟩
  exact lt_min (hs d ⟨h.1, (lt_min_iff.mp h.2).1⟩) (lt_min (by positivity) hu)

theorem restricted_fits {p : Data} {C u : ℝ} {w : Windows} {l : ℕ}
    (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p C)
    (hu : ∀ a : Data, a.b ∈ Ioo 0 u → a.ρ ∈ Ioo 0 u → SectionMargins a C)
    (h : Fits p l (restrictedWidths C u w)) :
    Fits p l w ∧ CutRange p ∧ SectionMargins p C := by
  obtain ⟨hχ,hB,b,D₀,hR,⟨hd,hd'⟩,⟨hb,hb'⟩,⟨hρ,hρ'⟩,hm⟩ := h
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hd'
  obtain ⟨hb₁, hb₂⟩ := lt_min_iff.mp hb'
  obtain ⟨hρ₁, hρ₂⟩ := lt_min_iff.mp hρ'
  obtain ⟨hb₃, hb₄⟩ := lt_min_iff.mp hb₂
  have hc := one_pos.trans_le ha.1
  refine ⟨⟨hχ,hB,b,D₀,hR,⟨hd,hd₁⟩,⟨hb,hb₁⟩,⟨hρ,hρ₁⟩,hm⟩,
    cutRange_of_budget p hh hL ha hχ hd hb hR ?_,
    hu p ⟨hb,hb₄⟩ ⟨hρ,(lt_min_iff.mp hρ₂).2⟩⟩
  linarith [(lt_div_iff₀ (show 0 < 4*C by positivity)).mp hd₂]

/-- A fixed cutoff, scale, pair of sections and rank exponent work for the whole
class. No rank, chart family or resolving test has entered their choice. -/
theorem simultaneous_fits (h : ℝ) (l : ℕ) {w : Windows} (hw : Positive w) :
    ∃ b ρ B K P₀, Rich l K ∧ Shared h b ρ B K P₀ ∧ (∀ R ∈ K, Fits (P₀ R) l w) ∧
      quadratic 0 ∈ K ∧ quadratic 2 ∈ K := by
  obtain ⟨χ,hχ⟩ := exists_Cutoff
  obtain ⟨D₀,hD,K,hK,hb⟩ := rich_budget l
  obtain ⟨hd,hs⟩ := hw χ hχ 1 one_pos D₀ hD
  obtain ⟨d,hd₁,hd₂⟩ := exists_between hd
  obtain ⟨b,hb₁,hb₂⟩ := exists_between (hs d ⟨hd₁,hd₂⟩)
  obtain ⟨ρ,hρ₁,hρ₂⟩ := exists_between (hs d ⟨hd₁,hd₂⟩)
  let B := max 1 (w.minB χ 1 D₀ d b ρ)
  let P₀ : Reaction → Data := fun R => ⟨h, Real.pi,R,χ,d,b,ρ,B,0⟩
  refine ⟨b,ρ,B,K,P₀,hK,fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,hK.models⟩
  exact fun R hR => ⟨hχ,le_max_left _ _,1,D₀,hb R hR,⟨hd₁,hd₂⟩,⟨hb₁,hb₂⟩,⟨hρ₁,hρ₂⟩,
    le_max_right _ _⟩

theorem available_self {p : Data} (ha : Admissible p.R) (hs : Sections p) (hc : CutRange p)
    (hf : FiniteCosts p) : Available p :=
  ⟨ha,p.R.g,0,contDiff_const,fun x => by simp,hs,hc,hf⟩

end FoldManifolds

