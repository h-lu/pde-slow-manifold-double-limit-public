module
public import Solution.Cut.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two independent input orders in the change of the cutoff differential
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s t e : ℝ} {n j l : ℕ} {x y z : X}

def cutSecond (p : Data) (M : ℝ) := 2*M + M*(8*p.d)

theorem product_weight (p : Data) (j : ℕ) (s t : ℝ) :
    (q p j)^((s+t-p.h-p.h)/2) = (q p j)^((s-p.h)/2)*(q p j)^((t-p.h)/2) := by
  rw [← Real.rpow_add (q_pos p j)]; congr 1; ring

theorem weighted_prefix_abs (hs : s ≤ p.h) (z : X) (j : ℕ) :
    (q p j)^((s-p.h)/2) * |z j| = absX (lower p s z) j := by
  rw [absX_apply,lower_coord p hs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _)]

theorem weighted_product_majorant {a b u v x y w M : ℝ} {A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : a*u ≤ A) (hB : b*v ≤ B) :
    a*b*(M*u*y + (x*(M*v) + M*u*v*w)) ≤
      M*A*(b*y) + (M*B*(a*x) + M*A*B*w) := by
  have hA' := (mul_nonneg ha hu).trans hA
  have hB' := (mul_nonneg hb hv).trans hB
  calc
    _ = M*(a*u)*(b*y) + (M*(b*v)*(a*x) + M*(a*u)*(b*v)*w) := by ring
    _ ≤ _ := by gcongr

variable (hχ : Cutoff p.χ) (hd : 0 < p.d) (h : RadialBound p M)
include hχ hd h

theorem cutD_weighted (hs : s ≤ p.h) (ht : t ≤ p.h) (x y z : X) :
    ‖lower p (s+t-p.h) (cutD hχ hd x z - cutD hχ hd y z)‖ ≤
      cutSecond p M * ‖lower p s (x-y)‖ * ‖lower p t z‖ := by
  let a := lower p s (x-y)
  let b := lower p t z
  let L := (M*‖a‖) • absX b + ((M*‖b‖) • absX a +
    (M*‖a‖*‖b‖) • (activeMask p x + activeMask p y))
  have hm := JetBounds.nn h
  have hi : ‖lower p (s+t-p.h) (cutD hχ hd x z - cutD hχ hd y z)‖ ≤ ‖L‖ := by
    apply norm_le_of_coords
    intro j
    rw [lower_coord p (by linarith : s+t-p.h ≤ p.h),abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _),product_weight]
    refine (mul_le_mul_of_nonneg_left (cutD_diff_row h hχ hd x y z j)
      (mul_nonneg (Real.rpow_pos_of_pos (q_pos _ _) _).le
        (Real.rpow_pos_of_pos (q_pos _ _) _).le)).trans ?_
    have H := weighted_product_majorant (M := M)
      (Real.rpow_pos_of_pos (q_pos p j) ((s-p.h)/2)).le
      (Real.rpow_pos_of_pos (q_pos p j) ((t-p.h)/2)).le hm
      (abs_nonneg ((x-y) j)) (abs_nonneg (z j))
      (add_nonneg (activeMask_nn p x j) (activeMask_nn p y j))
      (norm_nonneg _) (norm_nonneg _) (lower_prefix_weight hs (x-y) j)
      (lower_prefix_weight ht z j)
    rw [weighted_prefix_abs hs,weighted_prefix_abs ht] at H
    exact H.trans (le_abs_self _)
  have hm' := (norm_add_le _ _).trans
    (add_le_add (activeMask_bound hd x) (activeMask_bound hd y))
  refine hi.trans ((norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_))
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ M*‖a‖),
    Real.norm_of_nonneg (by positivity : 0 ≤ M*‖b‖),
    Real.norm_of_nonneg (by positivity : 0 ≤ M*‖a‖*‖b‖),norm_absX,norm_absX]
  refine (add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left hm'
    (by positivity : 0 ≤ M*‖a‖*‖b‖)) _) _).trans_eq ?_
  unfold a b cutSecond
  ring

end FoldManifolds

