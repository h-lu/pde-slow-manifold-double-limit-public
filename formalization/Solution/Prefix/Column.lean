module
public import Solution.Prefix.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact strong summability of the centered series and weak tail bounds
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {k : ℕ} {i E₀ : ℝ} {v : X} {r : ℕ → E}

def lengthFactor (p : Data) := max 1 ((μ p 1)^(-p.h))

theorem lengthFactor_pos (p : Data) : 0 < lengthFactor p :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem weight_to_power (hL : 0 < p.L) (hi : i ∈ Icc (-p.h) p.h) (hk : 0 < k) :
    (q p k)^((i-p.h)/2) ≤ lengthFactor p * (k:ℝ)^(i-p.h) := by
  have hm := μ_pos p hL (show 0 < 1 by decide)
  have he : (i-p.h)/2 ≤ 0 := by linarith [hi.2]
  have h₀ : μ p 1*(k:ℝ)^2 ≤ q p k := by rw [q,μ_eq_mul_sq p k,mul_comm]; linarith
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₀ he).trans ?_
  rw [Real.mul_rpow hm.le (by positivity),← Real.rpow_natCast_mul (by positivity),
    show (2:ℕ)*((i-p.h)/2) = i-p.h by push_cast; ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_total 1 (μ p 1) with h|h
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h he).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hm h
      (by linarith [hi.1] : -p.h ≤ (i-p.h)/2)).trans (le_max_right _ _)

theorem sum_shift_sq (v : X) (k : ℕ) (S : Finset ℕ) :
    ∑ m ∈ S, |v (m+k)|^2 ≤ ‖v‖^2 := by
  have he := sum_sq_le v (S.image (· + k))
  rw [Finset.sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)] at he
  simpa only [sq_abs] using he

theorem row_majorant_sum (hh : 1/2 < p.h) (hk : 0 < k) (n : ℕ) (v : X) :
    ∑ m ∈ Finset.range n, rowDecay p (m+k) * |v (m+k)| ≤
      seriesConstant p * (k:ℝ)^(-deltaH p) * ‖v‖ := by
  unfold seriesConstant
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (rowSeries_bound hh hk _) (sum_shift_sq v k _) (by positivity) (sq_nonneg _))

def ColumnControl (p : Data) (E₀ : ℝ) (v : X) (r : ℕ → E) :=
  ∀ j, ∀ i ∈ Icc (-p.h) p.h,
    ‖obs p i (r j)‖ ≤ E₀ * rowDecay p j * ((q p j)^((i-p.h)/2)*|v j|)

theorem ColumnControl.summable (hh : 1/2 < p.h) (h : ColumnControl p E₀ v r) :
    Summable r := by
  apply ((row_majorant hh v).mul_left E₀).of_norm_bounded
  intro j
  simpa only [obs_self,sub_self,zero_div,Real.rpow_zero,one_mul,mul_assoc] using
    h j p.h ⟨by linarith,le_rfl⟩

def sumLoss (p : Data) := lengthFactor p * seriesConstant p

theorem sumLoss_pos (hh : 1/2 < p.h) : 0 < sumLoss p := by
  have := deltaH_pos p hh
  exact mul_pos (lengthFactor_pos p) (Real.sqrt_pos_of_pos (by positivity))

theorem ColumnControl.tail (hh : 1/2 < p.h) (hL : 0 < p.L) (hE : 0 ≤ E₀)
    (h : ColumnControl p E₀ v r) (hk : 0 < k) (hi : i ∈ Icc (-p.h) p.h) :
    ‖obs p i (∑' m, r (m+k))‖ ≤
      E₀ * sumLoss p * (k:ℝ)^(i-p.h-deltaH p) * ‖v‖ := by
  have hS := (summable_nat_add_iff k).mpr (h.summable hh)
  have hT := (obsCL hi.2).hasSum hS.hasSum
  refine le_of_tendsto hT.tendsto_sum_nat.norm (Eventually.of_forall fun n => ?_)
  let B := E₀ * (lengthFactor p * (k:ℝ)^(i-p.h))
  have hB := lengthFactor_pos p
  have hB' : 0 ≤ B := by unfold B; positivity
  have h₀ := mul_le_mul_of_nonneg_left (row_majorant_sum hh hk n v) hB'
  refine (norm_sum_le _ _).trans (le_trans ?_ (h₀.trans_eq ?_))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => (h _ _ hi).trans ?_
    have he := (Real.rpow_le_rpow_of_nonpos (q_pos p k) (q_mono p (Nat.le_add_left k m))
      (show (i-p.h)/2 ≤ 0 by linarith [hi.2])).trans (weight_to_power hL hi hk)
    have hd := (rowDecay_pos p (show 0 < m+k by omega)).le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      (mul_nonneg hE hd)).trans_eq (by unfold B; ring)
  · rw [sub_eq_add_neg _ (deltaH p),Real.rpow_add (by positivity : 0 < (k:ℝ))]
    unfold B sumLoss; ring


end FoldManifolds
