module
public import Solution.Mixed.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refining any positive window by uniform mixed costs without changing the reactions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {w : Windows} {l : ℕ} {h K : ℝ}

theorem compCost_congr {u : Data} (hL : p.L = u.L)
    (C M : ℝ) (l : ℕ) (s : ℝ) : compCost p C M l s = compCost u C M l s := by
  have ht (a : ℝ) : productScale {p with h := a} = productScale {u with h := a} := by
    simp only [productScale,weights,q,μ,hL]
  induction l generalizing s with
  | zero => rfl
  | succ l ih => simp only [compCost,ih,ht]

def paramData (h : ℝ) (χ : ℝ → ℝ) (d v ρ : ℝ) : Data :=
  ⟨h,Real.pi,quadratic 0,χ,d,v,ρ,0,0⟩

theorem mixedExponent_data (hh : p.h = h) (hL : p.L = Real.pi)
    (l : ℕ) (b C : ℝ) :
    mixedExponent p l b C = mixedExponent (paramData h p.χ p.d p.b p.ρ) l b C := by
  let u := paramData h p.χ p.d p.b p.ρ
  have h₁ : p.h = u.h := hh
  have h₂ : p.L = u.L := hL
  have ht : productScale p = productScale u := by simp only [productScale,weights,q,μ,h₁,h₂]
  change _ = mixedExponent u l b C
  unfold mixedExponent stepExponent forceLip cutLip compositionLip compositionBound
  rw [ht,compCost_congr h₂,h₁]
  rfl

def stepWindows (h K : ℝ) (l : ℕ) (w : Windows) : Windows :=
  cutWidths K { w with
    minB := fun χ b C d v ρ => max (w.minB χ b C d v ρ)
      ((10*mixedExponent (paramData h χ d v ρ) l b C+1)/(min h 1 - 1/2)) }

theorem stepWindows_positive (h : ℝ) (hK : 1 ≤ K) (l : ℕ) (hw : Positive w) :
    Positive (stepWindows h K l w) := cutWidths_positive hK hw

def StepSupply (p : Data) (l : ℕ) (K : ℝ) :=
  ∃ b C, CutDomain p l K b C ∧ (10*mixedExponent p l b C+1)/deltaH p ≤ p.B ∧
    ∃ C₀ > 0, ∃ A > 0, UniformSteps p C₀ A

theorem stepWindows_fits (hh : 1/2 < h) (hl : h ≤ l) (hp : p.h = h) (hL : p.L = Real.pi)
    (ha : AlgebraBound p K) (hf : Fits p (l+1) (stepWindows h K l w)) :
    Fits p (l+1) w ∧ StepSupply p l K := by
  obtain ⟨hχ,hB,b,C,hR,⟨hd,hd'⟩,⟨hb,hb'⟩,⟨hρ,hρ'⟩,hm⟩ := hf
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  have hk := zero_lt_one.trans_le ha.1
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
  have hD : CutDomain p l K b C :=
    ⟨hh.trans_eq hp.symm,Real.pi_pos.trans_eq hL.symm,ha,hp.le.trans hl,hR,hχ,hd,hb,by
      linarith [(lt_div_iff₀ (by positivity : 0 < 4*K)).mp hd₂,
        (lt_div_iff₀ (by positivity : 0 < 4*K)).mp hb₂]⟩
  have hv : (10*mixedExponent p l b C+1)/deltaH p ≤ p.B := by
    rw [mixedExponent_data hp hL,deltaH,hp]; exact hm₂
  exact ⟨⟨hχ,hB,b,C,hR,⟨hd,hd₁⟩,⟨hb,hb₁⟩,⟨hρ,(lt_min_iff.mp hρ').1⟩,hm₁⟩,
    b,C,hD,hv,_,hD.exponent_pos,_,mul_pos (by norm_num) (Real.exp_pos _),
    hD.uniform_steps hB le_rfl hv⟩

theorem refine_step_windows (hh : 1/2 < h) (hl : h ≤ l) (hl' : 3 ≤ l+1)
    (hK : 1 ≤ K) (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a K)
    (hw : Positive w) :
    ∃ w' : Windows, Positive w' ∧ ∀ p : Data, p.h = h → p.L = Real.pi →
      Admissible p.R → Fits p (l+1) w' → Fits p (l+1) w ∧ Sections p ∧
        CutRange p ∧ SectionMargins p K ∧ StepSupply p l K := by
  obtain ⟨w',hw',h'⟩ := window_refinement hh hK ha (stepWindows_positive h hK l hw)
  refine ⟨w',hw',fun a h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨hf,hs,hc,hm⟩ := h' a (l+1) hl' h₁ h₂ h₃ h₄
  obtain ⟨hf',hg⟩ := stepWindows_fits hh hl h₁ h₂ (ha a h₁ h₂) hf
  exact ⟨hf',hs,hc,hm,hg⟩

theorem simultaneous_steps (hh : 1/2 < h) (hl : h ≤ l) (hl' : 3 ≤ l+1)
    (hK : 1 ≤ K) (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a K)
    (hw : Positive w) :
    ∃ b ρ B U P₀, Rich (l+1) U ∧ Shared h b ρ B U P₀ ∧
      (∀ R ∈ U, let a := P₀ R
        Fits a (l+1) w ∧ Sections a ∧ CutRange a ∧ SectionMargins a K ∧ StepSupply a l K) ∧
      quadratic 0 ∈ U ∧ quadratic 2 ∈ U := by
  obtain ⟨w',hw',hr⟩ := refine_step_windows hh hl hl' hK ha hw
  obtain ⟨b,ρ,B,U,P₀,hU,hp,hf,hm⟩ := simultaneous_fits h (l+1) hw'
  refine ⟨b,ρ,B,U,P₀,hU,hp,fun R hR => ?_,hm⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := hp R hR
  exact hr _ h₂ h₃ (by rw [h₁]; exact hU.1 _ hR) (hf R hR)


end FoldManifolds
