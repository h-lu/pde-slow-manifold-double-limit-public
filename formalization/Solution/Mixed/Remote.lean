module
public import Solution.Composition.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A distant Fourier coefficient of a product with a high-frequency factor
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {j k : ℕ} {i : ℝ} {v : X}

def TailOnly (j : ℕ) (v : X) : Prop := ∀ m < j, v m = 0

def remoteScale (p : Data) (k : ℕ) :=
  48 * (4:ℝ)^(p.h/2) * (q p k)^(-p.h/2)

theorem remoteScale_pos (p : Data) (k : ℕ) : 0 < remoteScale p k :=
  mul_pos (by positivity) (Real.rpow_pos_of_pos (q_pos _ _) _)

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem weights_antitone {l : ℕ} (hkl : k ≤ l) : |weights p l| ≤ (q p k)^(-p.h/2) := by
  rw [weights_apply p hh hL,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _)]
  exact Real.rpow_le_rpow_of_nonpos (q_pos _ _) (q_mono _ hkl) (by linarith)

theorem remote_term (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j) (hv : TailOnly j v)
    (u : X) (l m : ℕ) :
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
    by_cases hm : m < j
    · simp [lower_coord p hi.2,hv _ hm]
    have hw : |weights p l|+|weights p m|+|weights p k| ≤ 3*(q p k)^(-p.h/2) := by
      unfold Resonant at hres
      linarith [weights_antitone hh hL (show k ≤ l by omega),
        weights_antitone hh hL (show k ≤ m by omega),weights_antitone hh hL (le_refl k)]
    rw [mul_assoc (_ + _ + _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
      (by positivity : 0 ≤ |u l| * |lower p i v m|)) (by positivity : 0 ≤ 8 * (4:ℝ)^(p.h/2))).trans_eq ?_
    unfold remoteScale; ring
  next => simp

theorem remote_sum (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j) (hv : TailOnly j v)
    (u : X) (S T : Finset ℕ) :
    |(q p k)^(i/2)*(∑ l ∈ S, coeff p u l * ∑ m ∈ T, coeff p v m * triple p l m k)| ≤
      remoteScale p k * ‖u‖ * ‖lower p i v‖ := by
  have h := mul_le_mul_of_nonneg_left (sum_resonant_pair S T k u (lower p i v))
    (by have := remoteScale_pos p k; positivity : 0 ≤ remoteScale p k/2)
  refine le_trans ?_ (h.trans_eq (by ring))
  simp only [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => remote_term hh hL hi hk hv u l m))

theorem mulX_remote (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j) (hv : TailOnly j v)
    (u : X) : |lower p i (mulX p u v) k| ≤ remoteScale p k * ‖u‖ * ‖lower p i v‖ := by
  rw [lower_coord p hi.2,mulX_apply p hh hL,← mul_assoc,← Real.rpow_add (q_pos p k),
    show (i-p.h)/2+p.h/2 = i/2 by ring]
  refine le_of_tendsto (((hasSum_product_outer p hh hL u v k).tendsto_sum_nat.const_mul
    ((q p k)^(i/2))).abs) (Eventually.of_forall fun n => ?_)
  refine le_of_tendsto (((tendsto_finsetSum (Finset.range n) (fun l _ =>
    ((hasSum_product_inner p hh hL v l k).tendsto_sum_nat.const_mul (coeff p u l)))).const_mul
    ((q p k)^(i/2))).abs) (Eventually.of_forall fun m => ?_)
  exact remote_sum hh hL hi hk hv u _ _


end FoldManifolds
