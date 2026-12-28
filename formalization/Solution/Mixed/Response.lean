module
public import Solution.Dynamics.CutExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar heat identity with the datum imposed anywhere in the interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {l u τ t k : ℝ} {f x : ℝ → ℝ}

def response (k τ z : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-k*(t-τ))*z + ∫ r in τ..t, Real.exp (-k*(t-r))*f r

@[simp] theorem response_initial (k τ z : ℝ) (f : ℝ → ℝ) :
    response k τ z f τ = z := by simp [response]

theorem heat_time_iff (t τ k : ℝ) (x f : ℝ → ℝ) :
    x t = response k τ (x τ) f t ↔ Real.exp (k*t)*x t =
      Real.exp (k*τ)*x τ + ∫ r in τ..t, Real.exp (k*r)*f r := by
  unfold response
  simp_rw [heat_kernel_factor k,mul_assoc]
  rw [intervalIntegral.integral_const_mul,← mul_add,neg_mul,Real.exp_neg,← div_eq_inv_mul,eq_div_iff
    (Real.exp_pos _).ne',mul_comm (x t)]

theorem Heat.between (h : Heat k l u x f) (hf : ContinuousOn f (Icc l u))
    (hτ : τ ∈ Icc l u) (ht : t ∈ Icc l u) : x t = response k τ (x τ) f t := by
  have hc : ContinuousOn (fun r => Real.exp (k*r)*f r) (Icc l u) :=
    (show Continuous (fun r => Real.exp (k*r)) by fun_prop).continuousOn.fun_mul hf
  rw [heat_time_iff,(heat_time_iff _ _ _ _ _).mp (h t ht),(heat_time_iff _ _ _ _ _).mp (h τ hτ),
    add_assoc,intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) hτ)).intervalIntegrable)
      ((hc.mono (uIcc_subset_Icc hτ ht)).intervalIntegrable)]

theorem heat_of_response (hτ : τ ∈ Icc l u) (hf : ContinuousOn f (Icc l u))
    (h : ∀ t ∈ Icc l u, x t = response k τ (x τ) f t) : Heat k l u x f := by
  intro t ht
  have hl := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hc : ContinuousOn (fun r => Real.exp (k*r)*f r) (Icc l u) :=
    (show Continuous (fun r => Real.exp (k*r)) by fun_prop).continuousOn.fun_mul hf
  apply (heat_time_iff _ _ _ _ _).mpr
  rw [(heat_time_iff _ _ _ _ _).mp (h _ ht),(heat_time_iff _ _ _ _ _).mp (h _ hl),
    add_assoc,intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (uIcc_subset_Icc hτ hl)).intervalIntegrable)
      ((hc.mono (uIcc_subset_Icc hl ht)).intervalIntegrable)]

theorem response_sub (ht : t ∈ Icc l u) (hτ : τ ∈ Icc l u) {g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc l u)) (hg : ContinuousOn g (Icc l u)) (k a b : ℝ) :
    response k τ a f t - response k τ b g t = response k τ (a-b) (f-g) t := by
  have hc : Continuous (fun r => Real.exp (-k*(t-r))) := by fun_prop
  have hi := uIcc_subset_Icc hτ ht
  simp only [response,Pi.sub_apply,mul_sub _ (f _) (g _)]
  rw [intervalIntegral.integral_sub ((hc.continuousOn.fun_mul (hf.mono hi)).intervalIntegrable)
    ((hc.continuousOn.fun_mul (hg.mono hi)).intervalIntegrable)]
  ring

theorem response_zero (ht : t ∈ Icc l u) (hτ : τ ∈ Icc l u)
    (hf : ∀ s ∈ Icc l u, f s = 0) (k : ℝ) : response k τ 0 f t = 0 := by
  rw [response,mul_zero,zero_add,intervalIntegral.integral_congr (g := fun _ => 0)
    (fun r hr => by dsimp; rw [hf _ (uIcc_subset_Icc hτ ht hr),mul_zero]),
    intervalIntegral.integral_zero]

def edge (l u k : ℝ) := if 0 ≤ k then l else u

theorem edge_mem (h : l ≤ u) (k : ℝ) : edge l u k ∈ Icc l u := by
  unfold edge
  split <;> simp [h]

theorem edge_direction (ht : t ∈ Icc l u) (k : ℝ) :
    0 ≤ k*(t-edge l u k) := by
  unfold edge
  split
  next hk => exact mul_nonneg hk (sub_nonneg.mpr ht.1)
  next hk => exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hk) (sub_nonpos.mpr ht.2)


end FoldManifolds
