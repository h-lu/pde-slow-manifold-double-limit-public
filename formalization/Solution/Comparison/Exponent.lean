module
public import Solution.Comparison.Value
public import Solution.Starter.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single exponential envelope for all rank comparisons
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H D R c C₀ : ℝ}

theorem absorb_constant (a : ℝ) (hc : 1 ≤ c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), a ≤ Real.exp (c/e) := by
  simpa only [neg_zero,Real.rpow_zero,mul_one] using absorb_inverse_power a 0 hc

theorem absorb_over (a : ℝ) (hc : 1 ≤ c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), a/e ≤ Real.exp (c/e) := by
  simpa only [Real.rpow_neg_one,← div_eq_mul_inv] using absorb_inverse_power a 1 hc

theorem remoteFactor_bound (p : Data) (hc : 1 ≤ c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), remoteFactor p e ≤ Real.exp (c/e) := by
  filter_upwards [absorb_inverse_power (remoteFactor p 1) (p.h/2) hc,
    self_mem_nhdsWithin] with e he hpos
  refine le_trans (le_of_eq ?_) he
  have hp : 0 < e := hpos
  have := μ_nonneg p 1
  unfold remoteFactor
  rw [mul_one,show μ p 1 * e / 2 = μ p 1 / 2 * e by ring,
    Real.mul_rpow (by positivity) hp.le,neg_div]
  ring

theorem CutDomain.exponent_one (h : CutDomain p l K b C) :
    1 ≤ mixedExponent p l b C := by
  have h₁ := stepExponent_one h.entry h.lip_nonneg
  exact le_trans (by linarith : 1 ≤ 6*stepExponent p (forceLip p l b C)) (le_max_right _ _)

theorem ForceJets.column_gate (h : ForceJets p l K b C M)
    (hc : mixedExponent p l b C ≤ c) (hB : (10*(40*c)+1)/deltaH p ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ j ≥ J p e, ColumnGate p l b C M e j
      (strongConstant p (forceLip p l b C)) (Real.exp (c/e)) := by
  let H := strongConstant p (forceLip p l b C)
  have h₀ := h.exponent_one.trans hc
  have h₁ : stepExponent p (forceLip p l b C) ≤ c := by linarith [(max_le_iff.mp hc).2]
  have h₂ : (10*c+1)/deltaH p ≤ p.B :=
    (div_le_div_of_nonneg_right (by linarith) (deltaH_pos p h.order).le).trans hB
  filter_upwards [h.eventual_gate h₁ h₂,absorb_over (3*p.b+1) h₀,
    absorb_constant (2*fullLip p l b C) h₀,absorb_constant (jacLip p l b C M) h₀,
    absorb_constant (shiftRemote p l b C M) h₀,remoteFactor_bound p h₀,
    absorb_constant (8*H) h₀,absorb_constant (slowCharge p l b C M H) h₀]
    with e hg ht h₃ h₄ h₅ h₆ h₇ h₈ j hj
  have g := hg j hj
  refine ⟨⟨g,?_,h₃,h₄,h₅,h₆,h₇,h₈⟩,?_⟩
  · refine le_trans ?_ ht
    rw [le_div_iff₀ g.ep,timeSpan,last,sub_mul,div_mul_cancel₀ _ g.ep.ne']
    linarith [g.parameter.2,mul_le_mul_of_nonneg_right (past_bounds p h.order e).1 g.ep.le]
  · have h₉ := width_decay h.order g.ep (by linarith : 1 ≤ 40*c) hB hj
    refine (mul_le_mul_of_nonneg_right ?_ (rowDecay_pos _ g.row).le).trans h₉
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    simp only [div_eq_mul_inv]
    linarith only [mul_nonneg (zero_le_one.trans h₀) (inv_nonneg.mpr g.ep.le)]

theorem columnCost_formula (D : ℝ) : columnCost D = D^384 := by
  rw [columnCost,← pow_mul]

theorem assembly_decay (p : Data) (hc : 1 ≤ c)
    (he : e ∈ Ioc 0 1) (hs : Separated p (40*c) e) (hb : 12*rowSumCost p ≤ Real.exp (c/e)) :
    3*rowSumCost p*columnCost (Real.exp (c/e))*logLoss p (J p e) ≤ 1/4 := by
  let D := Real.exp (c/e)
  have hd : 1 ≤ D := Real.one_le_exp_iff.mpr (div_nonneg (zero_le_one.trans hc) he.1.le)
  have hL := logLoss_pos p (J_pos p e)
  have hD : 0 < D := Real.exp_pos _
  have h₁ : D^400*logLoss p (J p e) ≤ 1 := by
    have h₂ : D^400 = Real.exp (40*c/e)^10 := by
      unfold D
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [h₂,logLoss,← mul_assoc]
    exact hs.trans (pow_le_one₀ he.1.le he.2)
  have h₃ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by decide : 385 ≤ 400)) hL.le).trans h₁
  rw [columnCost_formula]
  change 3*rowSumCost p*D^384*logLoss p (J p e) ≤ 1/4
  change 12*rowSumCost p ≤ D at hb
  linarith only [h₃,mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ D^384*logLoss p (J p e))]

end FoldManifolds

