module
public import Solution.Prefix.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square summation of the single-column loss with its exact tail power
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {a : ℝ} {k : ℕ}

theorem power_step (ha : 0 < a) (hk : 0 < k) :
    a * ((k+1:ℕ):ℝ)^(-a-1) ≤ (k:ℝ)^(-a) - ((k+1:ℕ):ℝ)^(-a) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hd (x : ℝ) (hx : x ∈ Icc (k:ℝ) (k+1:ℕ)) :=
    Real.hasDerivAt_rpow_const (p := -a) (Or.inl (hk'.trans_le hx.1).ne')
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x => x^(-a)) (fun x => -a*x^(-a-1))
    (by exact_mod_cast Nat.lt_succ_self k : (k:ℝ) < (k+1:ℕ))
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  rw [show ((k+1:ℕ):ℝ) - k = 1 by push_cast; ring,div_one] at he
  have hi := Real.rpow_le_rpow_of_nonpos (hk'.trans hc.1) hc.2.le (show -a-1 ≤ 0 by linarith)
  linarith [mul_le_mul_of_nonneg_left hi ha.le]

theorem power_sum (ha : 0 < a) (hk : 0 < k) (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m+k:ℕ):ℝ)^(-a-1) ≤
      (1+a⁻¹) * (k:ℝ)^(-a) := by
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hi (n : ℕ) : (∑ m ∈ Finset.range (n+1), ((m+k:ℕ):ℝ)^(-a-1)) +
      a⁻¹*((n+k:ℕ):ℝ)^(-a) ≤ (1+a⁻¹)*(k:ℝ)^(-a) := by
    induction n with
    | zero =>
      rw [Finset.sum_range_one,zero_add,add_mul,one_mul]
      exact add_le_add (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)) le_rfl
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.succ_add]
      have ht := mul_le_mul_of_nonneg_left (power_step ha (show 0 < n+k by omega)) (inv_nonneg.mpr ha.le)
      rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at ht
      linarith
  cases n with
  | zero => rw [Finset.sum_range_zero]; positivity
  | succ n => exact le_trans (le_add_of_nonneg_right (by positivity)) (hi n)

def seriesConstant (p : Data) := Real.sqrt (1+(2*deltaH p)⁻¹)

theorem rowDecay_sq (p : Data) (k : ℕ) :
    (rowDecay p k)^2 = (k:ℝ)^(-(2*deltaH p)-1) := by
  rw [rowDecay,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  unfold deltaH
  push_cast
  ring

theorem rowSeries (hh : 1/2 < p.h) : Summable fun j => rowDecay p j ^ 2 := by
  simp only [rowDecay_sq]
  exact Real.summable_nat_rpow.mpr (by linarith [deltaH_pos p hh])

theorem rowSeries_bound (hh : 1/2 < p.h) (hk : 0 < k) (n : ℕ) :
    ∑ m ∈ Finset.range n, (rowDecay p (m+k))^2 ≤
      (seriesConstant p * (k:ℝ)^(-deltaH p))^2 := by
  have := deltaH_pos p hh
  simp only [rowDecay_sq,mul_pow,seriesConstant,Real.sq_sqrt (by positivity : 0 ≤ 1+(2*deltaH p)⁻¹)]
  rw [← Real.rpow_mul_natCast (by positivity),
    show -deltaH p*(2:ℕ) = -(2*deltaH p) by push_cast; ring]
  exact power_sum (by positivity) hk n

theorem row_majorant (hh : 1/2 < p.h) (v : X) :
    Summable fun j => rowDecay p j * |v j| := by
  refine ((rowSeries hh).add (hasSum_sq v).summable).of_norm_bounded fun j => ?_
  have hp : 0 ≤ rowDecay p j := by unfold rowDecay; positivity
  rw [Real.norm_of_nonneg (mul_nonneg hp (abs_nonneg _))]
  nlinarith [sq_nonneg (rowDecay p j-|v j|),sq_abs (v j),mul_nonneg hp (abs_nonneg (v j))]


end FoldManifolds

