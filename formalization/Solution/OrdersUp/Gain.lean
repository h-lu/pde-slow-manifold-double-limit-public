module
public import Solution.OrdersUp.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A gain of one order from coordinate bounds for the inhomogeneous terms
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}

def weightSum (p : Data) := ∑' j, (q p j)⁻¹

theorem weightSum_nn (p : Data) : 0 ≤ weightSum p :=
  tsum_nonneg (fun j => inv_nonneg.mpr (q_pos p j).le)

theorem rise_gain (hL : 0 < p.L) (h : Rise p (d+1) D₀ x) (hD : 0 ≤ D₁)
    (hr : ∀ j, (q p j)^(d+2) * (y j)^2 ≤ 2*((q p j)^(d+2)*(x j)^2+D₁)) :
    Rise p (d+1) (2*(D₀+D₁*weightSum p)) y := by
  have hs : Summable fun j => (q p j)⁻¹ := by
    simpa only [Real.rpow_neg_one] using! summable_q_neg {p with h := 1} (by norm_num) hL
  intro r
  have hu := hs.sum_le_tsum r (fun j _ => inv_nonneg.mpr (q_pos _ _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (h r) (mul_le_mul_of_nonneg_left hu hD)) zero_le_two)
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hi := (mul_le_mul_of_nonneg_right (hr j) (inv_nonneg.mpr (q_pos p j).le))
  rw [show d+2 = d+1+1 from rfl,pow_succ,mul_assoc 2,add_mul] at hi
  have he (t : ℝ) : q p j ^ (d+1) * q p j * t * (q p j)⁻¹ = q p j ^ (d+1) * t := by
    rw [mul_right_comm _ (q p j),mul_assoc,mul_inv_cancel₀ (q_pos p j).ne',mul_one]
  rwa [he,he] at hi

theorem rise_gain_zero (hL : 0 < p.L) (hD : 0 ≤ D₁)
    (hr : ∀ j, (q p j)^(d+2) * (y j)^2 ≤ D₁) :
    Rise p (d+1) (D₁*weightSum p) y := by
  have hs : Summable fun j => (q p j)⁻¹ := by
    simpa only [Real.rpow_neg_one] using! summable_q_neg {p with h := 1} (by norm_num) hL
  intro r
  have hu := hs.sum_le_tsum r (fun j _ => inv_nonneg.mpr (q_pos _ _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hD)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← div_eq_mul_inv,le_div_iff₀ (q_pos _ _),mul_right_comm,← pow_succ]
  exact hr j

end FoldManifolds
