module
public import Solution.WeakInput.Family
public import Solution.Frequency.Costs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial energies above the basic Hilbert order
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

def Rise (p : Data) (d : ℕ) (D₀ : ℝ) (x : X) :=
  ∀ r : Finset ℕ, ∑ j ∈ r, (q p j)^d * (x j)^2 ≤ D₀

theorem rise_zero (p : Data) (x : X) : Rise p 0 (‖x‖^2) x := by
  intro r
  simpa using ((hasSum_sq x).summable.sum_le_tsum r (fun _ _ => sq_nonneg _)).trans_eq
    (hasSum_sq x).tsum_eq

namespace Rise
variable (hx : Rise p d D₀ x)
include hx

theorem nn : 0 ≤ D₀ := by simpa using hx ∅

theorem row (j : ℕ) : (q p j)^d*(x j)^2 ≤ D₀ := by simpa using hx {j}

theorem mono (h : D₀ ≤ D₁) : Rise p d D₁ x := fun r => (hx r).trans h

theorem contract (h : ∀ j, |y j| ≤ |x j|) : Rise p d D₀ y := by
  intro r
  refine (Finset.sum_le_sum fun j _ => ?_).trans (hx r)
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h _)) (pow_nonneg (q_pos p _).le _)

theorem add (hy : Rise p d D₁ y) : Rise p d (2*(D₀+D₁)) (x+y) := by
  intro r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hx r) (hy r)) zero_le_two)
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [lp.coeFn_add,Pi.add_apply,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x j-y j)])
    (pow_nonneg (q_pos p j).le _)

theorem energy (r : Finset ℕ) : energySum p (p.h+d) r (coeff p x) ≤ D₀ := by
  refine le_trans (le_of_eq ?_) (hx r)
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff,mul_pow,← mul_assoc,← Real.rpow_mul_natCast (q_pos p _).le,
    ← Real.rpow_add (q_pos _ _),show p.h+d+-p.h/2*(↑(2:ℕ):ℝ) = d by push_cast; ring,
    Real.rpow_natCast]
end Rise

theorem rise_support (p : Data) (d : ℕ) (hx : P n x = x) (hn : 0 < n) :
    Rise p d ((q p n)^d*‖x‖^2) x := by
  intro r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rise_zero p x r) (pow_nonneg (q_pos _ _).le _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [pow_zero,one_mul]
  by_cases hj : keeps n j
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (q_pos _ _).le (q_mono p (hj.resolve_left hn.ne').le) _) (sq_nonneg _)
  simp [P_eq_iff.mp hx _ hj]

theorem rise_flat (p : Data) (d : ℕ) (a : ℝ) : Rise p d (a^2) (flat a) := by
  intro r
  refine le_trans (le_of_eq ?_) (rise_zero p (flat a) r |>.trans_eq
    (by rw [norm_flat,sq_abs]))
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = 0 <;> simp [h]

end FoldManifolds

