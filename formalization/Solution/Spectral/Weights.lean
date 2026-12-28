module
public import Solution.Spectral.Coordinates
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Observation at real orders, including negative orders
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem norm_le_of_coords_mul {x y : X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, |x j| ≤ C * |y j|) : ‖x‖ ≤ C * ‖y‖ := by
  calc
    _ ≤ ‖C • y‖ := norm_le_of_coords fun j => by simpa [abs_mul, abs_of_nonneg hC] using h j
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg hC]

variable (p : Data)

theorem μ_nonneg (j : ℕ) : 0 ≤ μ p j := sq_nonneg _
@[simp] theorem μ_zero : μ p 0 = 0 := by simp [μ]
@[simp] theorem q_zero : q p 0 = 1 := by simp [q]
theorem one_le_q (j : ℕ) : 1 ≤ q p j := le_add_of_nonneg_right (μ_nonneg p j)
theorem q_pos (j : ℕ) : 0 < q p j := zero_lt_one.trans_le (one_le_q p j)

theorem μ_eq_mul_sq (j : ℕ) : μ p j = (j : ℝ)^2 * μ p 1 := by
  simp only [μ, Nat.cast_one, one_mul]
  ring

theorem μ_mono : Monotone (μ p) := by
  intro i j hij
  rw [μ_eq_mul_sq p i, μ_eq_mul_sq p j]
  exact mul_le_mul_of_nonneg_right (by gcongr) (μ_nonneg p 1)

theorem q_mono : Monotone (q p) := fun _ _ h => add_le_add_right (μ_mono p h) _

theorem μ_pos (hL : 0 < p.L) {j : ℕ} (hj : 0 < j) : 0 < μ p j := by
  unfold μ
  positivity

theorem μ_pi (hL : p.L = Real.pi) (j : ℕ) : μ p j = (j:ℝ)^2 := by
  simp [μ, hL, Real.pi_ne_zero]

theorem weight_le_one {s : ℝ} (hs : s ≤ p.h) (j : ℕ) :
    (q p j)^((s-p.h)/2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_q _ _) (by linarith)

theorem lower_coord {s : ℝ} (hs : s ≤ p.h) (u : X) (j : ℕ) :
    lower p s u j = (q p j)^((s-p.h)/2) * u j := by
  apply pack_apply
  apply (lp.memℓp u).mono'
  intro k
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (q_pos p k) _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (weight_le_one p hs k)

theorem lower_apply {s : ℝ} (hs : s ≤ p.h) (u : X) (j : ℕ) :
    lower p s u j = (q p j)^(s/2) * coeff p u j := by
  rw [lower_coord p hs, coeff, ← mul_assoc, ← Real.rpow_add (q_pos _ _)]
  ring_nf

theorem hasSum_lower {s : ℝ} (hs : s ≤ p.h) (u : X) :
    HasSum (fun j => (q p j)^s * (coeff p u j)^2) (‖lower p s u‖^2) := by
  apply (hasSum_sq (lower p s u)).congr_fun
  intro j
  rw [lower_apply p hs, mul_pow, ← Real.rpow_mul_natCast (q_pos p j).le]
  norm_num

@[simp] theorem lower_self (u : X) : lower p p.h u = u :=
  eq_of_coords fun j => by simp [lower_coord p le_rfl]

theorem norm_lower_le {s : ℝ} (hs : s ≤ p.h) (u : X) : ‖lower p s u‖ ≤ ‖u‖ := by
  refine norm_le_of_coords fun j => ?_
  rw [lower_coord p hs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (q_pos p j) _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (weight_le_one p hs j)

theorem norm_lower_mono {s t : ℝ} (hst : s ≤ t) (ht : t ≤ p.h) (u : X) :
    ‖lower p s u‖ ≤ ‖lower p t u‖ := by
  refine norm_le_of_coords fun j => ?_
  rw [lower_coord p (hst.trans ht), lower_coord p ht, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (q_pos p j) _),
    abs_of_pos (Real.rpow_pos_of_pos (q_pos p j) _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_q p j) (by linarith)) (abs_nonneg _)

theorem lower_sub {s : ℝ} (hs : s ≤ p.h) (u v : X) :
    lower p s (u-v) = lower p s u - lower p s v :=
  eq_of_coords fun j => by simp [lower_coord p hs, mul_sub]

theorem lower_P {s : ℝ} (hs : s ≤ p.h) (u : X) (n : ℕ) :
    lower p s (P n u) = P n (lower p s u) :=
  eq_of_coords fun j => by by_cases h : keeps n j <;> simp [P_apply, h, lower_coord p hs]

theorem lower_tail_estimate {s : ℝ} (hs : s ≤ p.h) (u : X) (n : ℕ) :
    ‖lower p s (u - P n u)‖ ≤ (q p n)^((s-p.h)/2) * ‖u‖ := by
  refine norm_le_of_coords_mul (Real.rpow_pos_of_pos (q_pos _ _) _).le fun j => ?_
  rw [lower_coord p hs, lp.coeFn_sub, Pi.sub_apply, P_apply]
  split
  · rw [sub_self, mul_zero, abs_zero]
    exact mul_nonneg (Real.rpow_pos_of_pos (q_pos _ _) _).le (abs_nonneg _)
  · next h =>
    rw [sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (q_pos p j) _)]
    have hj : n ≤ j := le_of_not_gt fun hj => h (.inr hj)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (q_pos p n) (q_mono p hj) (by linarith)) (abs_nonneg _)

theorem lower_lipschitz {s : ℝ} (hs : s ≤ p.h) : LipschitzWith 1 (lower p s) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa [dist_eq_norm, ← lower_sub p hs] using norm_lower_le p hs (u-v)

theorem obs_sub {s : ℝ} (hs : s ≤ p.h) (x y : E) :
    obs p s (x-y) = obs p s x - obs p s y := by
  simp only [obs, WithLp.sub_fst, WithLp.sub_snd, lower_sub p hs]
  rfl

theorem norm_obs_le {s : ℝ} (hs : s ≤ p.h) (x : E) : ‖obs p s x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2 x]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_lower_le p hs x.fst) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_lower_le p hs x.snd) _)

theorem obs_lipschitz {s : ℝ} (hs : s ≤ p.h) : LipschitzWith 1 (obs p s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [dist_eq_norm, ← obs_sub p hs] using norm_obs_le p hs (x-y)

theorem summable_q_neg (hh : 1/2 < p.h) (hL : 0 < p.L) :
    Summable (fun j => (q p j)^(-p.h)) := by
  have h : Summable fun j : ℕ => (j:ℝ)^((2:ℝ)* -p.h) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply (h.mul_right ((μ p 1)^(-p.h))).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (q_pos p j) _).le,
    Real.rpow_mul (Nat.cast_nonneg j), Real.rpow_two,
    ← Real.mul_rpow (sq_nonneg _) (μ_nonneg _ _), ← μ_eq_mul_sq]
  exact Real.rpow_le_rpow_of_nonpos (μ_pos p hL hj)
    (le_add_of_nonneg_left zero_le_one) (by linarith)

/-- The summable weights are the dual vector for evaluation, before the cosine factors. -/
def weights : X := pack fun j => (q p j)^(-p.h/2)

theorem weights_apply (hh : 1/2 < p.h) (hL : 0 < p.L) (j : ℕ) :
    weights p j = (q p j)^(-p.h/2) := by
  apply pack_apply
  apply mem_sq_iff.mpr
  apply (summable_q_neg p hh hL).congr
  intro i
  rw [← Real.rpow_mul_natCast (q_pos p i).le]
  norm_num

theorem coeff_l1 (hh : 1/2 < p.h) (hL : 0 < p.L) (u : X) :
    Summable (fun j => |coeff p u j|) ∧ ∑' j, |coeff p u j| ≤ ‖weights p‖ * ‖u‖ := by
  have hp : Real.HolderConjugate (2:ENNReal).toReal (2:ENNReal).toReal := by
    simpa using Real.HolderConjugate.two_two
  simpa only [coeff, Real.norm_eq_abs, abs_mul, weights_apply p hh hL] using
    lp.tsum_mul_le_mul_norm hp (weights p) u


end FoldManifolds

