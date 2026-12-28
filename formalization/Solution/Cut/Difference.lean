module
public import Solution.Cut.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A pointwise bound for the change of the prefix differential
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s t e : ℝ} {n j l : ℕ} {x y z : X}

variable (h : RadialBound p M)
include h
theorem rowFactor_stable (x y : X) (j : ℕ) :
    |rowFactor p x j - rowFactor p y j| ≤ M*‖P (j+1) (x-y)‖ := by
  rw [P_sub,← Real.norm_eq_abs]
  change ‖radialCut p (P (j+1) x) - radialCut p (P (j+1) y)‖ ≤ _
  exact JetBounds.diff (k := 1) (u := radialCut p) h convex_univ (mem_univ (P (j+1) y)) (mem_univ (P (j+1) x))

theorem prefixSlope_product_aux (x y z : X) (j : ℕ)
    (hx : ‖P (j+1) x‖ < 2*(2*p.d)) :
    |x j * prefixSlope p x z j - y j * prefixSlope p y z j| ≤
      |(x-y) j| * (M * ‖P (j+1) z‖) +
      M * ‖P (j+1) (x-y)‖ * ‖P (j+1) z‖ * (activeMask p x j + activeMask p y j) := by
  rw [show x j * prefixSlope p x z j - y j * prefixSlope p y z j =
    (x j - y j)*prefixSlope p y z j +
      (prefixSlope p x z j - prefixSlope p y z j)*x j by ring,lp.coeFn_sub,Pi.sub_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hm := JetBounds.nn h
  exact add_le_add (mul_le_mul_of_nonneg_left (prefixSlope_bound h _ _ _) (abs_nonneg _))
    (mul_le_mul (prefixSlope_diff h _ _ _ _) (by rw [activeMask_eq hx]; exact le_add_of_nonneg_right (activeMask_nn _ _ _)) (abs_nonneg _) (by positivity))

theorem prefixSlope_product (hχ : Cutoff p.χ) (hd : 0 < p.d) (x y z : X) (j : ℕ) :
    |x j * prefixSlope p x z j - y j * prefixSlope p y z j| ≤
      |(x-y) j| * (M * ‖P (j+1) z‖) +
      M * ‖P (j+1) (x-y)‖ * ‖P (j+1) z‖ * (activeMask p x j + activeMask p y j) := by
  rcases lt_or_ge ‖P (j+1) x‖ (2*(2*p.d)) with hx|hx
  · exact prefixSlope_product_aux h x y z j hx
  rcases lt_or_ge ‖P (j+1) y‖ (2*(2*p.d)) with hy|hy
  · have hi := prefixSlope_product_aux h y x z j hy
    rwa [abs_sub_comm,lp.coeFn_sub,Pi.sub_apply,abs_sub_comm (y j),
      ← Pi.sub_apply,← lp.coeFn_sub,P_sub,norm_sub_rev,← P_sub,
      add_comm (activeMask p y j)] at hi
  rw [prefixSlope_zero hχ hd hx,prefixSlope_zero hχ hd hy,mul_zero,mul_zero,
    sub_zero,abs_zero]
  have hm := JetBounds.nn h
  have hx' := activeMask_nn p x j
  have hy' := activeMask_nn p y j
  positivity

theorem cutD_diff_row (hχ : Cutoff p.χ) (hd : 0 < p.d) (x y z : X) (j : ℕ) :
    |(cutD hχ hd x z - cutD hχ hd y z) j| ≤
      M*‖P (j+1) (x-y)‖ * |z j| +
      (|(x-y) j| * (M * ‖P (j+1) z‖) +
      M * ‖P (j+1) (x-y)‖ * ‖P (j+1) z‖ * (activeMask p x j + activeMask p y j)) := by
  rw [lp.coeFn_sub,Pi.sub_apply,cutD_apply hχ hd,cutD_apply hχ hd,
    add_sub_add_comm,← sub_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (prefixSlope_product h hχ hd x y z j))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (rowFactor_stable h _ _ _) (abs_nonneg _)

end FoldManifolds
