module
public import Solution.Window.RowCost
public import Solution.Window.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank and cutoff windows for simultaneous exceptional-row estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {C h : ℝ} {l : ℕ} {w : Windows}

def profileConstant (χ : ℝ → ℝ) := Classical.epsilon (ProfileBound χ)

theorem profileConstant_spec {χ : ℝ → ℝ} (h : Cutoff χ) : ProfileBound χ (profileConstant χ) :=
  Classical.epsilon_spec h.profile_bound

def rowWindows (h : ℝ) (w : Windows) : Windows :=
  { w with
    minB := fun χ b D₀ d v ρ => max (w.minB χ b D₀ d v ρ)
      ((10*rowExponent v D₀ (profileConstant χ)+1)/(min h 1 - 1/2))}

theorem rowWindows_positive (h : ℝ) (hw : Positive w) : Positive (rowWindows h w) := hw

def UniformRows (p : Data) := ∃ C₀ > 0, ∀ᶠ e in 𝓝[>] (0:ℝ),
    Separated p C₀ e ∧ ∀ r : ℝ, ∀ n : ℕ, ∀ ζ, RowCost {p with r := r} n e (Real.exp (C₀/e)) ζ

theorem rowWindows_fits {u : ℝ} (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p C)
    (hl : 1 ≤ l) (h : Fits p l (restrictedWidths C u (rowWindows p.h w))) :
    Fits p l (restrictedWidths C u w) ∧ UniformRows p := by
  obtain ⟨hχ,hB,b,D,hR,hd,hb,hρ,hbnd⟩ := h
  obtain ⟨hm,hm'⟩ := max_le_iff.mp hbnd
  refine ⟨⟨hχ,hB,b,D,hR,hd,hb,hρ,hm⟩,_,rowExponent_pos hb.1 hR.2.1 (profileConstant p.χ),?_⟩
  have hs : 2*p.b+C*(2*p.d) ≤ b := by
    have hC := one_pos.trans_le ha.1
    have h₁ := (lt_min_iff.mp hd.2).2
    have h₂ := (lt_min_iff.mp (lt_min_iff.mp hb.2).2).1
    linarith [(lt_div_iff₀ (by positivity : 0 < 4*C)).mp h₁]
  filter_upwards [eventually_separated p hh hB (C := rowExponent p.b D (profileConstant p.χ)) hm',
    Ioc_mem_nhdsGT hb.1] with e he he'
  exact ⟨he,fun _ => row_cost_of_budget hh hL ha hχ (profileConstant_spec hχ)
    hd.1 hl hR hs le_rfl he'⟩

theorem refine_row_windows (hh : 1/2 < h) (hC : 1 ≤ C)
    (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a C) (hw : Positive w) :
    ∃ w' : Windows, Positive w' ∧ ∀ p : Data, ∀ l : ℕ, 3 ≤ l → p.h = h →
      p.L = Real.pi → Admissible p.R → Fits p l w' →
        Fits p l w ∧ Sections p ∧ CutRange p ∧ SectionMargins p C ∧ UniformRows p := by
  obtain ⟨u,hu,hu'⟩ := small_section_margins C
  obtain ⟨w',hw',hs⟩ := section_refinement (restricted_positive hC hu (rowWindows_positive h hw))
  refine ⟨w',hw',fun p l hl hp hL hg hf => ?_⟩
  obtain ⟨hf',hsec⟩ := hs p l hl hL hg hf
  rw [← hp] at hf'
  have hh' := hh.trans_eq hp.symm
  have hL' := Real.pi_pos.trans_eq hL.symm
  obtain ⟨hf'',hr⟩ := rowWindows_fits hh' hL' (ha p hp hL) (by omega : 1 ≤ l) hf'
  obtain ⟨hf''',hc,hm⟩ := restricted_fits hh' hL' (ha p hp hL) hu' hf''
  exact ⟨hf''',hsec,hc,hm,hr⟩

theorem simultaneous_rows (hh : 1/2 < h) (hC : 1 ≤ C)
    (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a C)
    (hw : Positive w) (hl : 3 ≤ l) :
    ∃ b ρ B K P₀, Rich l K ∧ Shared h b ρ B K P₀ ∧ (∀ R ∈ K, Fits (P₀ R) l w ∧
      Sections (P₀ R) ∧ CutRange (P₀ R) ∧ SectionMargins (P₀ R) C ∧ UniformRows (P₀ R)) ∧
      quadratic 0 ∈ K ∧ quadratic 2 ∈ K := by
  obtain ⟨w',hw',he⟩ := refine_row_windows hh hC ha hw
  obtain ⟨b,ρ,B,K,P₀,hK,hp,hf,hm⟩ := simultaneous_fits h l hw'
  refine ⟨b,ρ,B,K,P₀,hK,hp,fun R hR => ?_,hm⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := hp R hR
  exact he _ _ hl h₂ h₃ (by rw [h₁]; exact hK.1 _ hR) (hf R hR)


end FoldManifolds
