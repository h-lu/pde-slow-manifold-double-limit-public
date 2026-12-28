module
public import Solution.WeakFlux.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A backwards low row and its quadratic leading term
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {a₀ b₀ c₀ U₀ V₀ H₀ C₀ : ℝ} {X₀ X₁ Z W₀ W₁ Y Y₀ : ℝ → X}

def delivered (ν : ℕ → ℝ) (l u : ℝ) (f : ℝ → X) (j : ℕ) :=
  ∫ t in l..u, Real.exp (ν j*(t-l)) * f t j

theorem Diffusion.low_return (h : Diffusion ν l u x f) (hj : x u j = 0) :
    -(x l j) = delivered ν l u f j := by
  rw [h.between (right_mem_Icc.mpr h.order) (left_mem_Icc.mpr h.order) j,response,
    hj,mul_zero,zero_add,intervalIntegral.integral_symm,neg_neg]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [neg_mul,← mul_neg,neg_sub]

theorem delivered_difference (hi : i ≤ p.h) (h : l ≤ u) (hj : ν j ≤ b)
    (hf : ContinuousOn f (Icc l u)) (hg : ContinuousOn g (Icc l u))
    (hB : Area l u B (fun t => ‖roll p i b l (f-g) t‖)) :
    |(q p j)^((i-p.h)/2) * (delivered ν l u f j - delivered ν l u g j)| ≤ B := by
  have hc (x : ℝ → X) (hx : ContinuousOn x (Icc l u)) :
      IntervalIntegrable (fun t => Real.exp (ν j*(t-l)) * x t j) volume l u :=
    ((show Continuous (fun t => Real.exp (ν j*(t-l))) by fun_prop).continuousOn.mul
      ((coeffCL j).continuous.comp_continuousOn hx)).intervalIntegrable_of_Icc h
  rw [delivered,delivered,← intervalIntegral.integral_sub (hc f hf) (hc g hg),
    ← intervalIntegral.integral_const_mul,← Real.norm_eq_abs]
  refine hB.estimate (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) ?_
  rw [uIcc_of_le h]
  intro t ht
  refine le_trans ?_ (coord_le (roll p i b l (f-g) t) j)
  rw [roll_coord hi,Pi.sub_apply,lp.coeFn_sub,Pi.sub_apply,Real.norm_eq_abs,← mul_sub,
    abs_mul,abs_mul (_ ^ _),abs_mul (Real.exp _),abs_mul (Real.exp _),
    abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr ht.1))) (abs_nonneg _))
      (abs_nonneg _)

end FoldManifolds
