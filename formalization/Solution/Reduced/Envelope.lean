module
public import Solution.Mixed.Integral
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A square-summable envelope for mild paths with bounded mean-free forcing
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {x : X} {u t k M B : ℝ} {y f : ℝ → ℝ}

theorem inv_laplace_sq (p : Data) (M : ℝ) : Memℓp (fun j => M / μ p j) 2 := by
  apply mem_sq_iff.mpr
  have hh : Summable (fun j : ℕ => ((j:ℝ)^4)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  apply (hh.mul_right ((M / μ p 1)^2)).congr
  intro j
  rw [μ_eq_mul_sq p j,show (j:ℝ)^4 = ((j:ℝ)^2)^2 by ring]
  simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]; ring

def heatEnvelope (p : Data) (x : X) (M : ℝ) :=
  pack (fun j => |x j| + M / μ p j)

theorem heatEnvelope_apply (p : Data) (x : X) (M : ℝ) (j : ℕ) :
    heatEnvelope p x M j = |x j| + M / μ p j := by
  apply pack_apply
  have h : Memℓp (fun j => |x j|) 2 := (lp.memℓp x).mono' (fun j => by simp)
  exact h.add (inv_laplace_sq p M)

theorem Heat.row_bound (h : Heat k 0 u y f) (hk : 0 < k) (hm : 0 ≤ M)
    (hf : ∀ r ∈ Icc 0 u, |f r| ≤ M) (ht : t ∈ Icc 0 u) :
    |y t| ≤ |y 0| + M/k := by
  rw [h _ ht]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sub_nonneg.mpr ht.1)))
  · rw [← Real.norm_eq_abs]
    refine norm_integral_decaying hk hm (fun r hr => ?_)
    rw [uIcc_of_le ht.1] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr hr.2),Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hf _ (Icc_subset_Icc_right ht.2 hr)) (Real.exp_pos _).le

structure HeatPath (p : Data) (x : X) (M u : ℝ) (v F : ℝ → X) : Prop where
  start : v 0 = x
  cont : ContinuousOn v (Icc 0 u)
  load : ContinuousOn F (Icc 0 u)
  bound : ∀ t ∈ Icc 0 u, ‖F t‖ ≤ M
  zero : ∀ t ∈ Icc 0 u, F t 0 = 0
  heat : ∀ j, Heat (μ p j) 0 u (fun t => v t j) (fun t => F t j)

namespace HeatPath
variable {v F : ℝ → X} (h : HeatPath p x M u v F)
include h

theorem mean (ht : t ∈ Icc 0 u) : v t 0 = x 0 := by
  have hh := h.heat 0 t ht
  dsimp only at hh
  rw [hh,μ_zero,neg_zero,zero_mul,Real.exp_zero,one_mul,h.start]
  have hi : EqOn (fun r => Real.exp (-0*(t-r))*F r 0) (fun _ => 0) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact fun r hr => by dsimp only; rw [h.zero _ (Icc_subset_Icc_right ht.2 hr),mul_zero]
  simp only [neg_zero] at hi
  rw [intervalIntegral.integral_congr hi,intervalIntegral.integral_zero,add_zero]

theorem envelope (hL : 0 < p.L) (ht : t ∈ Icc 0 u) (j : ℕ) :
    |v t j| ≤ heatEnvelope p x M j := by
  rw [heatEnvelope_apply]
  cases j with
  | zero => simp [h.mean ht]
  | succ j =>
    have hi := (h.heat (j+1)).row_bound (μ_pos _ hL (Nat.succ_pos _))
      ((norm_nonneg _).trans (h.bound _ ht)) (fun _ hr =>
        (coord_le _ _).trans (h.bound _ hr)) ht
    rwa [h.start] at hi

end HeatPath


end FoldManifolds
