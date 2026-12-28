module
public import Solution.Mixed.Solve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The full OneStep and StepCost clauses at one shared exponent
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n l : ℕ} {e K b C C₀ E₀ : ℝ}

theorem OneStep.stepCost (h : OneStep p n e E₀ C) : StepCost p n e E₀ C := by
  intro τ hτ j hj Z hz hr x Y hY t ht
  obtain ⟨Y',_,hu,hb⟩ := h τ hτ j hj.1 (.inr hj.2) Z hz hr x
  rw [hu Y hY ht]
  exact hb t ht

theorem CutDomain.oneStep (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hg : ∀ j ≥ J p e, StepGate p e j (forceLip p l b C) (remoteBase p l b C e)
      (strongConstant p (forceLip p l b C)) (Real.exp ((C₀/6)/e))) (n : ℕ) :
    OneStep p n e (Real.exp (C₀/e)) (8*strongConstant p (forceLip p l b C)) := by
  intro τ hτ j hj hn Z hz _ x
  have g := hg j hj
  have ht := g.observe hτ
  obtain ⟨Y,hY,hu⟩ := h.mixed_solve he g ht hz hn x
  refine ⟨Y,hY,hu,fun t h' => ?_⟩
  have hb := h.mixed_estimate he g ht hz hY h'
  rw [← Real.exp_nat_mul,show (6:ℕ)*((C₀/6)/e) = C₀/e by push_cast; ring] at hb
  exact hb

def mixedExponent (p : Data) (l : ℕ) (b C : ℝ) :=
  max (rowExponent p.b C (profileConstant p.χ)) (6*stepExponent p (forceLip p l b C))

def UniformSteps (p : Data) (C₀ A : ℝ) :=
  ∀ᶠ e in 𝓝[>] (0:ℝ), Separated p C₀ e ∧ ∀ r : ℝ, ∀ n : ℕ,
    let a := {p with r := r}
    (∀ ζ, RowCost a n e (Real.exp (C₀/e)) ζ) ∧
    OneStep a n e (Real.exp (C₀/e)) A ∧ StepCost a n e (Real.exp (C₀/e)) A

theorem CutDomain.exponent_pos (h : CutDomain p l K b C) : 0 < mixedExponent p l b C :=
  (rowExponent_pos h.entry h.budget.2.1 _).trans_le (le_max_left _ _)

theorem CutDomain.uniform_steps (h : CutDomain p l K b C) (hB : 1 ≤ p.B)
    (hc : mixedExponent p l b C ≤ C₀) (hb : (10*C₀+1)/deltaH p ≤ p.B) :
    UniformSteps p C₀ (8*strongConstant p (forceLip p l b C)) := by
  obtain ⟨hr,hs⟩ := max_le_iff.mp hc
  have h₀ := h.exponent_pos.trans_le hc
  have h₁ : stepExponent p (forceLip p l b C) ≤ C₀/6 := by linarith
  have h₂ : (10*(C₀/6)+1)/deltaH p ≤ p.B :=
    (div_le_div_of_nonneg_right (by linarith) (deltaH_pos p h.order).le).trans hb
  have h₃ : 2*p.b + K*(2*p.d) ≤ b := by
    have h₄ := le_mul_of_one_le_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.entry.le) h.alg.1
    linarith [h.margin]
  filter_upwards [eventually_separated p h.order hB hb,h.eventual_gate h₁ h₂,
    Ioc_mem_nhdsGT h.entry] with e he hg he'
  refine ⟨he,fun r n => ?_⟩
  have ho := h.oneStep he' hg n
  exact ⟨row_cost_of_budget h.order h.length h.alg h.cutoff (profileConstant_spec h.cutoff)
    h.scale (by omega : 1 ≤ l+1) h.budget h₃ hr he' n,ho,ho.stepCost⟩


end FoldManifolds
