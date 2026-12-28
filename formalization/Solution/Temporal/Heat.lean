module
public import Solution.LinearFlow.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operator norm of a relative change of heat time, including zero modes
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e K b C M D₀ D₁ τ u t s v r a δ R B L H : ℝ}
  {Y Z F G : Path} {x y : E}

theorem relative_exponential (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    |Real.exp (-((1+δ)*a))-Real.exp (-a)| ≤ δ := by
  have h₁ := mul_nonneg hδ ha
  have h₂ : Real.exp (-((1+δ)*a)) ≤ Real.exp (-a) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr h₂),neg_sub,
    show -((1+δ)*a) = -a+-(δ*a) by ring,Real.exp_add,← mul_one_sub]
  have h₃ : 1-Real.exp (-(δ*a)) ≤ δ*a := by linarith [Real.add_one_le_exp (-(δ*a))]
  refine (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le).trans ?_
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm δ]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) hδ

theorem relative_diagonal (ν : ℕ → ℝ) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (x : X) :
    ‖diagonal (damping ν ((1+δ)*t)) x - diagonal (damping ν t) x‖ ≤ δ*‖x‖ := by
  apply norm_le_of_coords_mul hδ
  intro j
  have hp := mul_nonneg (show 0 ≤ 1+δ by positivity) ht
  rw [lp.coeFn_sub,Pi.sub_apply,diagonal_apply (damping_le _ _),diagonal_apply (damping_le _ _),
    ← sub_mul,abs_mul,damping,damping,max_eq_right ht,max_eq_right hp,
    show -max 0 (ν j)*((1+δ)*t) = -((1+δ)*(max 0 (ν j)*t)) by ring,neg_mul]
  exact mul_le_mul_of_nonneg_right (relative_exponential
    (mul_nonneg (le_max_left _ _) ht) hδ) (abs_nonneg _)

theorem relative_heat (p : Data) (e : ℝ) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (x : E) :
    ‖heatPair p e ((1+δ)*t) x - heatPair p e t x‖ ≤ δ*‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hδ (norm_nonneg _))
  rw [WithLp.prod_norm_sq_eq_of_L2,mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add,
    ← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (relative_diagonal (μ p) ht hδ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (relative_diagonal (fun j => e*μ p j) ht hδ _) _)

theorem relative_heat_source (p : Data) (e : ℝ) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hx : ‖x‖ ≤ B) (y : E) :
    ‖(1+δ) • heatPair p e ((1+δ)*t) x - heatPair p e t y‖ ≤ 2*δ*B + ‖x-y‖ := by
  let z := heatPair p e ((1+δ)*t) x
  have h₁ := mul_le_mul_of_nonneg_left ((heatPair_norm p e ((1+δ)*t) x).trans hx) hδ
  have h₂ := (relative_heat p e ht hδ x).trans (mul_le_mul_of_nonneg_left hx hδ)
  have h₃ := heatPair_norm p e t (x-y)
  rw [heatPair_sub] at h₃
  refine (norm_sub_le_norm_sub_add_norm_sub _ (heatPair p e t x) _).trans (add_le_add ?_ h₃)
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
  rw [add_smul,one_smul,show heatPair p e ((1+δ)*t) x = z from rfl,add_sub_cancel_left,
    norm_smul,Real.norm_of_nonneg hδ]
  unfold z
  linarith

end FoldManifolds

