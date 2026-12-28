module
public import Solution.Continuation.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical allowances under the given separation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l j n : ℕ} {e K b C M H D R c C₀ C₁ ζ T : ℝ}

def bandSize (C₀ e : ℝ) := Real.exp ((C₀/6)/e)

theorem bandSize_pow (C₀ e : ℝ) : bandSize C₀ e ^ 6 = Real.exp (C₀/e) := by
  rw [bandSize,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem Separated.row_budget (hs : Separated p C₀ e) (hh : 1/2 < p.h)
    (he : e ∈ Ioc 0 (1/16)) (hC : 0 ≤ C₀) (hj : J p e ≤ j) :
    bandSize C₀ e ^ 32 * rowDecay p j ≤ 1 := by
  have hj' : 1 ≤ (J p e:ℝ) := by exact_mod_cast J_pos p e
  have hd : rowDecay p j ≤ (J p e:ℝ)^(-deltaH p) := by
    refine le_trans (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hj')
      (show (J p e:ℝ) ≤ j by exact_mod_cast hj)
      (show -min p.h 1 ≤ 0 from neg_nonpos.mpr (le_min (by linarith) zero_le_one))) ?_
    exact Real.rpow_le_rpow_of_exponent_le hj' (by unfold deltaH; linarith)
  have h₀ : 1 ≤ bandSize C₀ e := Real.one_le_exp_iff.mpr
    (div_nonneg (div_nonneg hC (by norm_num)) he.1.le)
  have h₁ : bandSize C₀ e ^ 32 ≤ Real.exp (C₀/e)^10 := by
    rw [← bandSize_pow,← pow_mul]
    exact pow_le_pow_right₀ h₀ (by decide)
  refine (mul_le_mul h₁ hd (rowDecay_pos _ ((J_pos p e).trans_le hj)).le (by positivity)).trans ?_
  have h₂ := (hs.small hC he).2
  have h₃ := mul_le_mul_of_nonneg_left (log2_lower (J_pos p e))
    (by positivity : 0 ≤ Real.exp (C₀/e)^10 * (J p e:ℝ)^(-deltaH p))
  change Real.exp (C₀/e)^10*(J p e:ℝ)^(-deltaH p)*Real.log (2*J p e) ≤ e^10 at hs
  linarith only [hs,h₂,h₃]

theorem positive_remote (p : Data) (l : ℕ) (b C : ℝ) (h : 0 < c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), remoteBase p l b C e ≤ Real.exp (c/e) := by
  filter_upwards [positive_power_budget (remoteBase p l b C 1) (p.h/2) h,
    self_mem_nhdsWithin] with e he hpos
  refine le_trans (le_of_eq ?_) he
  have hp : 0 < e := hpos
  have := μ_nonneg p 1
  unfold remoteBase
  rw [mul_one,show μ p 1 * e / 2 = μ p 1 / 2 * e by ring,
    Real.mul_rpow (by positivity) hp.le,neg_div]
  ring

theorem positive_gap (p : Data) (h : 0 < c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (μ p 1*e/4)⁻¹ ≤ Real.exp (c/e) := by
  filter_upwards [positive_power_budget (μ p 1/4)⁻¹ 1 h] with e he
  simpa only [Real.rpow_neg_one,show μ p 1*e/4 = μ p 1/4*e by ring,mul_inv] using he

theorem positive_remoteFactor (p : Data) (hc : 0 < c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), remoteFactor p e ≤ Real.exp (c/e) := by
  filter_upwards [positive_power_budget (remoteFactor p 1) (p.h/2) hc,
    self_mem_nhdsWithin] with e he hpos
  refine le_trans (le_of_eq ?_) he
  have hp : 0 < e := hpos
  have := μ_nonneg p 1
  unfold remoteFactor
  rw [mul_one,show μ p 1 * e / 2 = μ p 1 / 2 * e by ring,
    Real.mul_rpow (by positivity) hp.le,neg_div]
  ring


theorem eventual_row_band (L : ℝ) (hζ : 0 < ζ) (hB : 1 ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ j ≥ J p e, L ≤ ζ*e*j := by
  filter_upwards [positive_over_budget (L/ζ) (zero_lt_one.trans_le hB),
    self_mem_nhdsWithin] with e hh he j hj
  have hp : 0 < e := he
  have h₀ := hh.trans ((J_lower p e).trans (show (J p e:ℝ) ≤ j by exact_mod_cast hj))
  rw [div_div,div_le_iff₀ (by positivity)] at h₀
  linarith

end FoldManifolds

