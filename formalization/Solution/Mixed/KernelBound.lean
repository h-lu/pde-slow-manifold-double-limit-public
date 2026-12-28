module
public import Solution.Mixed.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform gap estimates on every subset of nondistinguished coordinates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {i a B l u t τ : ℝ} {F : ℝ → X}
  {d : ℕ → ℝ} {R : ℕ → Prop}

theorem directed_gap (hd : ∀ k, R k → a ≤ |d k|) (S : ℕ → Prop) (t : ℝ) (x : X) :
    ‖selectRows R (directed d S t x)‖ ≤ Real.exp (-a*|t|)*‖x‖ := by
  apply norm_le_of_coords_mul (Real.exp_pos _).le
  intro k
  rw [selectRows_apply,directed_apply]
  by_cases hr : R k
  · rw [ite_eq_left hr]
    split
    · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (hd _ hr)) (abs_nonneg _))) (abs_nonneg _)
    · rw [abs_zero]; positivity
  · rw [ite_eq_right hr,abs_zero]; positivity

theorem greenPart_gap (ha : 0 < a) (hd : ∀ k, R k → a ≤ |d k|) (S : ℕ → Prop)
    (hτ : τ ∈ Icc l u) (ht : t ∈ Icc l u) (hc : Continuous F)
    (hb : ∀ r ∈ Icc l u, ‖F r‖ ≤ B) :
    ‖selectRows R (greenPart d S τ F t)‖ ≤ B / a := by
  rw [greenPart,← (selectRows R).intervalIntegral_comp_comm (directed_integrable _ _ _ _ hc)]
  exact norm_integral_decaying ha ((norm_nonneg _).trans (hb _ ht)) fun r hr =>
    (directed_gap hd S _ _).trans (mul_le_mul_of_nonneg_left
      (hb _ (uIcc_subset_Icc hτ ht hr)) (Real.exp_pos _).le)

theorem green_gap (ha : 0 < a) (hd : ∀ k, R k → a ≤ |d k|) (ht : t ∈ Icc l u)
    (hc : Continuous F) (hb : ∀ r ∈ Icc l u, ‖F r‖ ≤ B) :
    ‖selectRows R (green d l u F t)‖ ≤ 2 * (B / a) := by
  have hu := ht.1.trans ht.2
  rw [green,Pi.add_apply,map_add,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (greenPart_gap ha hd _ (left_mem_Icc.mpr hu) ht hc hb)
    (greenPart_gap ha hd _ (right_mem_Icc.mpr hu) ht hc hb))

theorem lower_directed (hi : i ≤ p.h) (d : ℕ → ℝ) (S : ℕ → Prop) (t : ℝ) (x : X) :
    lower p i (directed d S t x) = directed d S t (lower p i x) := by
  refine eq_of_coords fun j => ?_
  by_cases h : S j <;> simp [directed_apply,lower_coord p hi,h,mul_left_comm]

theorem lower_green (hi : i ≤ p.h) (d : ℕ → ℝ) (l u t : ℝ) (hc : Continuous F) :
    lower p i (green d l u F t) = green d l u (lower p i ∘ F) t := by
  have he (S : ℕ → Prop) (τ : ℝ) : lower p i (greenPart d S τ F t) =
      greenPart d S τ (lower p i ∘ F) t := by
    rw [← lowerCL_apply hi,greenPart,
      ← (lowerCL hi).intervalIntegral_comp_comm (directed_integrable _ _ _ _ hc)]
    simp only [lowerCL_apply,lower_directed hi,greenPart,Function.comp_apply]
  rw [green,green,Pi.add_apply,Pi.add_apply,lower_add p hi,he,he]


end FoldManifolds

