module
public import Solution.Starter.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite windows with a reserve in the exponent and a rich class at the same widths
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l : ℕ} {K h D₀ : ℝ} {w : Windows}

def forceWindows (h K D₀ : ℝ) (l : ℕ) (w : Windows) : Windows :=
  cutWidths K { w with
    minB := fun χ b C d v ρ => max (w.minB χ b C d v ρ)
      ((10*(D₀*mixedExponent (paramData h χ d v ρ) l b C)+1)/(min h 1-1/2)) }

def ForceSupply (p : Data) (l : ℕ) (K D₀ : ℝ) :=
  ∃ b C M, ForceJets p l K b C M ∧
    (10*(D₀*mixedExponent p l b C)+1)/deltaH p ≤ p.B

theorem forceWindows_fits (hh : 1/2 < h) (hl : h ≤ l) (hp : p.h = h) (hL : p.L = Real.pi)
    (ha : AlgebraBound p K) (hf : Fits p (l+2) (forceWindows h K D₀ l w)) :
    Fits p (l+2) w ∧ ForceSupply p l K D₀ := by
  obtain ⟨hχ,hB,b,C,hR,⟨hd,hd'⟩,⟨hb,hb'⟩,⟨hρ,hρ'⟩,hm⟩ := hf
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  have hk := zero_lt_one.trans_le ha.1
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
  have hD : CutDomain p (l+1) K b C :=
    ⟨hh.trans_eq hp.symm,Real.pi_pos.trans_eq hL.symm,ha,hp.le.trans
      (hl.trans (Nat.cast_le.mpr (Nat.le_succ l))),hR,hχ,hd,hb,by
      linarith [(lt_div_iff₀ (by positivity : 0 < 4*K)).mp hd₂,
        (lt_div_iff₀ (by positivity : 0 < 4*K)).mp hb₂]⟩
  obtain ⟨M,hM⟩ := radialCut_jets hχ hd 2
  refine ⟨⟨hχ,hB,b,C,hR,⟨hd,hd₁⟩,⟨hb,hb₁⟩,⟨hρ,(lt_min_iff.mp hρ').1⟩,hm₁⟩,
    b,C,M,hD.force_jets (hp.le.trans hl) hM,?_⟩
  rw [mixedExponent_data hp hL,deltaH,hp]
  exact hm₂

theorem refine_force_windows (hh : 1/2 < h) (hl : h ≤ l) (hl' : 3 ≤ l+2)
    (hK : 1 ≤ K) (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a K)
    (hw : Positive w) (D₀ : ℝ) :
    ∃ w' : Windows, Positive w' ∧ ∀ p : Data, p.h = h → p.L = Real.pi →
      Admissible p.R → Fits p (l+2) w' → Fits p (l+2) w ∧ Sections p ∧
        CutRange p ∧ SectionMargins p K ∧ ForceSupply p l K D₀ := by
  have hu : Positive (forceWindows h K D₀ l w) := cutWidths_positive hK hw
  obtain ⟨w',hw',h'⟩ := window_refinement hh hK ha hu
  refine ⟨w',hw',fun a h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨hf,hs,hc,hm⟩ := h' a (l+2) hl' h₁ h₂ h₃ h₄
  obtain ⟨hf',hg⟩ := forceWindows_fits hh hl h₁ h₂ (ha a h₁ h₂) hf
  exact ⟨hf',hs,hc,hm,hg⟩

theorem ForceSupply.start (hv : ForceSupply p l K D₀) (hD : 1 ≤ D₀)
    (hB : 1 ≤ p.B) (hs : Sections p) (ha : Admissible p.R) (hm : SectionMargins p K) :
    ∃ C₀ > 0, ∃ q : ChartPlan p C₀, q.enlargement K ∧
      ∃ E ∈ Ioc 0 q.E, ∃ κ : ℕ → Critical, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ raw E', E' ∈ Ioc 0 E → let S := q.family r E' κ raw
        SectionCore {p with r := r} K S ∧ StartingCharts {p with r := r} q.c q.M S := by
  obtain ⟨b,C,M,h,h₁⟩ := hv
  have hc := le_mul_of_one_le_left h.exponent_pos.le hD
  have hu := h.uniform_steps hB hc h₁
  obtain ⟨E,hE,c,hd,R,hR,ρ,hρ,A,u,t,h₂,hq⟩ := hs.scalar_choice ha h.order hB
    (zero_lt_one.trans_le h.alg.1) hm
  obtain ⟨q,ht,hy,he⟩ := hu.plan h.toCutDomain hB (mul_pos (by norm_num) (Real.exp_pos _))
    hE.1 hd hR hρ h₂
  exact ⟨_,h.exponent_pos.trans_le hc,q,fun hf S hE' hy' hu' =>
    hq hf S (hE'.trans ht) (hy'.trans hy) (hu'.trans he),q.section_starting h hs ha hc⟩


end FoldManifolds
