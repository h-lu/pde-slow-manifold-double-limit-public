module
public import Solution.Passage.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict margins on the enlarged quadratic passage for fixed sections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {e C c R r t u δ : ℝ} {y : ℝ → ℝ}

theorem Sections.quadratic_mean (hs : Sections p) (hf : p.R.f = (quadratic 2).f) :
    |ub p| = Real.sqrt (p.b+2*p.b^2) := by
  have he := hs.base.2
  rw [hf] at he
  change (ub p)^2 - p.b - 2*p.b^2 = 0 at he
  rw [show p.b+2*p.b^2 = (ub p)^2 by linarith,Real.sqrt_sq_eq_abs]

theorem Sections.margin (hs : Sections p) (hC : 0 < C) (hm : SectionMargins p C)
    (hf : p.R.f = (quadratic 2).f) :
    max |ub p| p.ρ < A₀/100/(4*C) := by
  rw [lt_div_iff₀ (by positivity),mul_comm,hs.quadratic_mean hf]
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hm.2.2.1

def PassageMargin (p : Data) (C δ e t : ℝ) (y : ℝ → ℝ) :=
  ∀ s ∈ Icc (past p e) t,
    HasDerivAt y (p.R.f (y s,clock p e s,e)) s ∧
    4*C*|y s| ≤ A₀/100-δ ∧ |1+4*clock p e s| ≤ 2-δ

theorem PreparedPassage.margin (h : PreparedPassage p e (past p e) c r R y u t)
    (hh : 1/2 < p.h) (hC : 0 < C) (he : 0 < e)
    (hR : 4*C*R ≤ A₀/100-δ) (hδ : 1+4*(p.b+e) ≤ 2-δ) :
    PassageMargin p C δ e t y := by
  intro s hs
  have h₀ := h.range _ hs
  have ht := (le_div_iff₀ he).mp (hs.2.trans h.early)
  have hl := mul_le_mul_of_nonneg_left ((past_bounds p hh e).1.trans hs.1) he.le
  refine ⟨h₀.2.1,(mul_le_mul_of_nonneg_left h₀.1.le (by positivity)).trans hR,?_⟩
  rw [clock,abs_le]
  constructor <;> linarith

theorem Sections.passages_margin (hs : Sections p) (hr : Admissible p.R)
    (hh : 1/2 < p.h) (hB : 1 ≤ p.B) (hC : 0 < C) (hm : SectionMargins p C) :
    ∃ R ∈ Ioo (max |ub p| p.ρ) p.d, ∃ c > 0, ∃ r ∈ Ioo p.ρ R, ∃ δ > 0,
      ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ y u t, PreparedPassage p e (past p e) c r R y u t ∧
        (p.R.f = (quadratic 2).f → PassageMargin p C δ e t y) := by
  by_cases hf : p.R.f = (quadratic 2).f
  · obtain ⟨R,hR,c,hc,r,hr',hp⟩ := hs.passages hr (lt_min hs.2.2.1 (hs.margin hC hm hf))
    have h₁ := (lt_div_iff₀ (by positivity : 0 < 4*C)).mp (lt_min_iff.mp hR.2).2
    obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (show 0 < A₀/100 - 4*C*R by linarith)
      (show 0 < 2-(1+4*p.b) by linarith [hm.2.2.2]))
    obtain ⟨ha,hb⟩ := lt_min_iff.mp hδ'
    refine ⟨R,⟨hR.1,(lt_min_iff.mp hR.2).1⟩,c,hc,r,hr',δ,hδ,?_⟩
    filter_upwards [hp,Ioc_mem_nhdsGT (by linarith : 0 < (2-δ-(1+4*p.b))/4)] with e he he'
    obtain ⟨y,u,t,hy⟩ := he _ (past_short hh hB he'.1)
    exact ⟨y,u,t,hy,fun _ => hy.margin hh hC he'.1 (by linarith) (by linarith [he'.2])⟩
  · obtain ⟨R,hR,c,hc,r,hr',hp⟩ := hs.passages hr hs.2.2.1
    refine ⟨R,hR,c,hc,r,hr',1,zero_lt_one,?_⟩
    filter_upwards [hp,self_mem_nhdsWithin] with e he he'
    obtain ⟨y,u,t,hy⟩ := he _ (past_short hh hB he')
    exact ⟨y,u,t,hy,fun h' => (hf h').elim⟩


end FoldManifolds
