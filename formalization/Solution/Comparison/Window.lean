module
public import Solution.Comparison.Exponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous spectral windows for all positive ranks
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H D R c C₀ : ℝ}

def strongStep (p : Data) (l : ℕ) (b C : ℝ) := strongConstant p (forceLip p l b C)
def stableColumn (p : Data) (l : ℕ) (b C M : ℝ) :=
  columnUniform p l b C M (strongStep p l b C)

theorem ForceJets.chain_gate (h : ForceJets p l K b C M)
    (hc : mixedExponent p l b C ≤ c) (hB : (10*(40*c)+1)/deltaH p ≤ p.B)
    (hb : 1 ≤ p.B) (hr : R ≤ 1) (hr' : 4*stableColumn p l b C M*R ≤ 1/4) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ChainGate p l b C M e (strongStep p l b C) (Real.exp (c/e)) R := by
  have h₀ := h.exponent_one.trans hc
  filter_upwards [h.column_gate hc hB,eventually_separated p h.order hb hB,
    absorb_constant (12*rowSumCost p) h₀,Ioc_mem_nhdsGT h.entry] with e hg hs h₁ he
  have g := hg _ le_rfl
  exact ⟨he,hr,hg,h.order,h.length,g.ep,by unfold columnCost; positivity,g.uniform_nn h,
    assembly_decay p h₀ ⟨g.ep,by linarith [g.parameter.2]⟩ hs h₁,hr'⟩

theorem ChainGate.compare_cost (g : ChainGate p l b C M e H D R)
    (hO : omittedCost p l b C e H ≤ D)
    (hI : inverseScale p/e*(2*forceBound p l b C) ≤ D) :
    2*rankBound p l b C e H D D ≤ D^400 := by
  have h₀ := g.initial.pos
  have h₁ := g.initial.one
  have h₂ := mul_le_mul_of_nonneg_left hO (show 0 ≤ columnCost D by unfold columnCost; positivity)
  rw [columnCost_formula] at h₂
  have h₃ : D ≤ D^385 := by simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : 1 ≤ 385)
  have h₄ : 32*D^385 ≤ D^387 := by
    have hh : 32 ≤ D^2 := by nlinarith [g.initial.large]
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ D^385)).trans_eq (by ring)
  unfold rankBound rankBase
  rw [columnCost_formula]
  linarith only [hI,h₂,h₃,h₄,pow_le_pow_right₀ h₁ (by decide : 387 ≤ 400)]

theorem absorb_rank_cost (p : Data) (l : ℕ) (b C H : ℝ) (hc : 1 ≤ c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), omittedCost p l b C e H ≤ Real.exp (c/e) ∧
      inverseScale p/e*(2*forceBound p l b C) ≤ Real.exp (c/e) := by
  filter_upwards [absorb_over (4*(forceLip p l b C*(8*H))*inverseScale p) hc,
    absorb_over (inverseScale p*(2*forceBound p l b C)) hc] with e h₁ h₂
  unfold omittedCost
  exact ⟨le_trans (le_of_eq (by ring)) h₁,le_trans (le_of_eq (by ring)) h₂⟩

theorem exp_power_cost (he : 0 < e) (n : ℕ) (hc : n*c ≤ C₀) :
    Real.exp (c/e)^n ≤ Real.exp (C₀/e) := by
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hc he.le

theorem ForceJets.compare_window (h : ForceJets p l K b C M)
    (hc : mixedExponent p l b C ≤ c) (hC : 400*c ≤ C₀)
    (hb : 1 ≤ p.B) (hB : (10*C₀+1)/deltaH p ≤ p.B)
    (hr : 2*p.r ≤ 1) (hr' : 4*stableColumn p l b C M*(2*p.r) ≤ 1/4) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ S : Family,
      (∀ n, Construction p n e (S.A e) (S.crit n) (S.m e n)) →
      ∀ n, StarterBounds p S n e (Real.exp (c/e)) → PrefixComparison p S n e (Real.exp (C₀/e)) := by
  have h₀ := h.exponent_one.trans hc
  have h₁ : (10*(40*c)+1)/deltaH p ≤ p.B :=
    (div_le_div_of_nonneg_right (by linarith) (deltaH_pos p h.order).le).trans hB
  filter_upwards [h.chain_gate hc h₁ hb hr hr',
    absorb_rank_cost p l b C (strongStep p l b C) h₀] with e hg ho S ht n hs
  exact hg.prefix_comparison h ht (Real.exp_pos _).le hs
    ((hg.compare_cost ho.1 ho.2).trans (exp_power_cost hg.parameter.1 400 (by simpa using hC)))

end FoldManifolds

