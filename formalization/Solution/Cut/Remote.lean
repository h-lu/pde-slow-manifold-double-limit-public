module
public import Solution.Cut.Orders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The distant coefficient with a strong high input and weak multiplier
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s i t e : ℝ} {n j l k : ℕ} {x y : E} {z a : ℝ × E} {F : Scalar}
variable {a₁ a₂ : ℝ}

section
variable {v : X}
variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL
theorem remote_left_term (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j) (u : X) (hv : TailOnly j u) (l m : ℕ) :
    |(q p k)^(i/2)*(coeff p u l * (coeff p v m * triple p l m k))| ≤
      remoteScale p k / 2 * (if Resonant k l m then |u l| * |lower p i v m| else 0) := by
  have hr : Resonant l m k ↔ Resonant k l m := by unfold Resonant; omega
  have h :
      |(q p k)^(i/2)*(coeff p u l * (coeff p v m * triple p l m k))| ≤
        8*(4:ℝ)^(p.h/2) * (if Resonant k l m then
          (|weights p l|+|weights p m|+|weights p k|)*|u l| * |lower p i v m| else 0) := by
    have h₁ := product_term_le p hh hL hi u v (axis k) l m k
    have h₂ := product_term_le p hh hL hi u v (-(axis k)) l m k
    rw [abs_le,neg_le]
    exact ⟨by simpa [hr] using h₂,by simpa [hr] using h₁⟩
  refine h.trans ?_
  split
  next hres =>
    by_cases hm : l < j
    · simp [hv _ hm]
    have hw : |weights p l|+|weights p m|+|weights p k| ≤ 3*(q p k)^(-p.h/2) := by
      unfold Resonant at hres
      linarith [weights_antitone hh hL (show k ≤ l by omega),
        weights_antitone hh hL (show k ≤ m by omega),weights_antitone hh hL (le_refl k)]
    rw [mul_assoc (_ + _ + _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
      (by positivity : 0 ≤ |u l| * |lower p i v m|)) (by positivity : 0 ≤ 8 * (4:ℝ)^(p.h/2))).trans_eq ?_
    unfold remoteScale; ring
  next => simp

theorem remote_left_sum (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j) (u : X) (hv : TailOnly j u) (S T : Finset ℕ) :
    |(q p k)^(i/2)*(∑ l ∈ S, coeff p u l * ∑ m ∈ T, coeff p v m * triple p l m k)| ≤
      remoteScale p k * ‖u‖ * ‖lower p i v‖ := by
  have h := mul_le_mul_of_nonneg_left (sum_resonant_pair S T k u (lower p i v))
    (by have := remoteScale_pos p k; positivity : 0 ≤ remoteScale p k/2)
  refine le_trans ?_ (h.trans_eq (by ring))
  simp only [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => remote_left_term hh hL hi hk u hv l m))

theorem mulX_remote_left (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j) (u : X) (hv : TailOnly j u) : |lower p i (mulX p u v) k| ≤ remoteScale p k * ‖u‖ * ‖lower p i v‖ := by
  rw [lower_coord p hi.2,mulX_apply p hh hL,← mul_assoc,← Real.rpow_add (q_pos p k),
    show (i-p.h)/2+p.h/2 = i/2 by ring]
  refine le_of_tendsto (((hasSum_product_outer p hh hL u v k).tendsto_sum_nat.const_mul
    ((q p k)^(i/2))).abs) (Eventually.of_forall fun n => ?_)
  refine le_of_tendsto (((tendsto_finsetSum (Finset.range n) (fun l _ =>
    ((hasSum_product_inner p hh hL v l k).tendsto_sum_nat.const_mul (coeff p u l)))).const_mul
    ((q p k)^(i/2))).abs) (Eventually.of_forall fun m => ?_)
  exact remote_left_sum hh hL hi hk u hv _ _



end

theorem WeakOrders.remote (h : WeakOrders p i a₁ a₂) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hk : 2*k ≤ j) {v : X} (hv : TailOnly j v) (u : X) :
    |lower p i (mulX p u v) k| ≤ remoteScale p k * ‖lower p a₁ u‖ * ‖lower p a₂ v‖ := by
  rcases h.split with ha|ha
  · rw [ha.1,ha.2,lower_self,mulX_comm,mul_right_comm]
    exact mulX_remote_left hh hL h.output hk v hv
  · rw [ha.1,ha.2,lower_self]
    exact mulX_remote hh hL h.output hk hv _

end FoldManifolds

