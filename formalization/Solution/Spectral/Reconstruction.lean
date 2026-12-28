module
public import Solution.Spectral.Cosine
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous reconstruction and recovery of every stored coordinate
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable (p : Data)

theorem norm_summand_le (u : X) (j : ℕ) (s : ℝ) :
    ‖coeff p u j * basis p j s‖ ≤ |coeff p u j| * 2 := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_basis_le _ _ _) (abs_nonneg _)

theorem field_flat (b s : ℝ) : field p (flat b) s = b := by
  rw [field, tsum_eq_single 0]
  · simp [coeff]
  · intro j hj
    simp [coeff, hj]

theorem field_P (u : X) {n : ℕ} (hn : 0 < n) (s : ℝ) :
    field p (P n u) s = ∑ j ∈ Finset.range n, coeff p u j * basis p j s := by
  rw [field, tsum_eq_sum (s := Finset.range n)]
  · exact Finset.sum_congr rfl fun j hj => by
      simp [coeff, P_apply, keeps, Finset.mem_range.mp hj]
  · intro j hj
    simp [coeff, P_apply, keeps, pde, hn.ne', Finset.mem_range.not.mp hj]

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem continuous_field (u : X) : Continuous (field p u) :=
  continuous_tsum (f := fun j s => coeff p u j * basis p j s)
    (fun j => continuous_const.mul (continuous_basis p j))
    ((coeff_l1 p hh hL u).1.mul_right 2) (norm_summand_le p u)

theorem hasSum_field (u : X) (s : ℝ) :
    HasSum (fun j => coeff p u j * basis p j s) (field p u s) :=
  (((coeff_l1 p hh hL u).1.mul_right 2).of_norm_bounded
    (fun j => norm_summand_le p u j s)).hasSum

theorem abs_field_le (u : X) (s : ℝ) :
    |field p u s| ≤ 2 * ‖weights p‖ * ‖u‖ := by
  obtain ⟨hs, hu⟩ := coeff_l1 p hh hL u
  have h := (hs.mul_right 2).of_nonneg_of_le (fun j => norm_nonneg _)
    (fun j => norm_summand_le p u j s)
  rw [← Real.norm_eq_abs, field]
  refine (norm_tsum_le_tsum_norm h).trans
    ((h.tsum_le_tsum (fun j => norm_summand_le p u j s) (hs.mul_right 2)).trans ?_)
  rw [tsum_mul_right]
  linarith

theorem field_sub (u v : X) (s : ℝ) : field p (u-v) s = field p u s - field p v s := by
  refine (hasSum_field p hh hL (u-v) s).unique ?_
  apply ((hasSum_field p hh hL u s).sub (hasSum_field p hh hL v s)).congr_fun
  intro j
  simp [coeff, mul_sub, sub_mul]

theorem field_add (u v : X) (s : ℝ) : field p (u+v) s = field p u s + field p v s := by
  refine (hasSum_field p hh hL (u+v) s).unique ?_
  apply ((hasSum_field p hh hL u s).add (hasSum_field p hh hL v s)).congr_fun
  intro j
  simp [coeff, mul_add, add_mul]

theorem field_smul (c : ℝ) (u : X) (s : ℝ) : field p (c • u) s = c * field p u s := by
  refine (hasSum_field p hh hL (c • u) s).unique ?_
  apply ((hasSum_field p hh hL u s).mul_left c).congr_fun
  intro j
  simp only [coeff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem field_point_le (u v : X) (s : ℝ) :
    |field p u s - field p v s| ≤ 2 * ‖weights p‖ * ‖u-v‖ := by
  rw [← field_sub p hh hL]
  exact abs_field_le p hh hL (u-v) s

/-- The Fourier sum can be paired against any bounded continuous test on the interval. -/
theorem hasSum_field_integral (u : X) {g : ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ s, |g s| ≤ C) :
    HasSum (fun j => coeff p u j * ∫ s in (-p.L/2)..(p.L/2), basis p j s * g s)
      (∫ s in (-p.L/2)..(p.L/2), field p u s * g s) := by
  have hab : -p.L/2 ≤ p.L/2 := by linarith
  simp_rw [intervalIntegral.integral_of_le hab]
  let F₀ := fun j s => coeff p u j * basis p j s * g s
  have h : HasSum (fun j => ∫ s in Ioc (-p.L/2) (p.L/2), F₀ j s)
      (∫ s in Ioc (-p.L/2) (p.L/2), field p u s * g s) := by
    refine hasSum_integral_of_dominated_convergence (F := F₀) (f := fun s => field p u s * g s)
      (fun j _ => |coeff p u j| * 2 * C) (fun j => ?_) (fun j => ?_) ?_ ?_ ?_
    · exact (show Continuous (F₀ j) by unfold F₀; fun_prop).aestronglyMeasurable
    · apply Eventually.of_forall
      intro s
      unfold F₀
      rw [norm_mul]
      exact mul_le_mul (norm_summand_le p u j s)
        (by simpa only [Real.norm_eq_abs] using hC s) (norm_nonneg _) (by positivity)
    · exact Eventually.of_forall fun _ => ((coeff_l1 p hh hL u).1.mul_right 2).mul_right C
    · exact integrableOn_const (by simp)
    · exact Eventually.of_forall fun s => (hasSum_field p hh hL u s).mul_right (g s)
  refine h.congr_fun fun j => ?_
  simp only [F₀, mul_assoc, integral_const_mul]

theorem integral_field_basis (u : X) (j : ℕ) :
    (∫ s in (-p.L/2)..(p.L/2), field p u s * basis p j s) = coeff p u j * p.L := by
  refine (hasSum_field_integral p hh hL u (continuous_basis p j) (abs_basis_le p j)).unique ?_
  simp_rw [integral_basis_mul p hL]
  apply (hasSum_ite_eq j (coeff p u j * p.L) _).congr_fun
  intro k
  by_cases h : k = j <;> simp [h]

theorem recover_mode (u : X) (j : ℕ) :
    mode p (fun x => x.1) 0 (pt u 0) j = u j := by
  change (q p j)^(p.h/2) * ((∫ s in (-p.L/2)..(p.L/2), field p u s * basis p j s) / p.L) = _
  rw [integral_field_basis p hh hL, mul_div_cancel_right₀ _ hL.ne', coeff, ← mul_assoc,
    ← Real.rpow_add (q_pos p j), show p.h/2 + -p.h/2 = 0 by ring, Real.rpow_zero, one_mul]

theorem field_injective : Function.Injective (field p) := by
  intro u v h
  apply eq_of_coords
  intro j
  have H := integral_field_basis p hh hL u j
  rw [h, integral_field_basis p hh hL] at H
  exact (mul_left_cancel₀ (Real.rpow_pos_of_pos (q_pos p j) (-p.h/2)).ne'
    (mul_right_cancel₀ hL.ne' H)).symm

/-- All four clauses of the frozen spectral interpretation, at arbitrary positive length. -/
theorem scale_of_order_length : Scale p :=
  ⟨fun u => ⟨continuous_field p hh hL u, hasSum_field p hh hL u⟩,
   recover_mode p hh hL, P_apply, fun _ hs u =>
   ⟨lower_apply p hs u, hasSum_lower p hs u⟩⟩

end FoldManifolds
