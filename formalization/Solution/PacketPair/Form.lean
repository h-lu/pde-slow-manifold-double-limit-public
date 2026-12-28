module
public import Solution.Reentry.Foot
public import Solution.Waves.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinearity of the low quadratic response of a free heat packet
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}
variable {i₀ j₀ k₀ k₁ r₀ r₁ l₀ : ℕ} {X₀ X₁ X₂ : X} {a₀ b₀ c₀ a₁ b₁ : ℝ}

def pulseForm (p : Data) (e a : ℝ) (j : ℕ) (v w : X) :=
  delivered (slowRate p e) 0 (last p e) (fun t => slowProduct p pde a
    (freeHeat (slowRate p e) 0 v t) (freeHeat (slowRate p e) 0 w t)) j

theorem pulseForm_comm (v w : X) :
    pulseForm p e a j v w = pulseForm p e a j w v := by
  unfold pulseForm
  exact congrArg (fun f => delivered (slowRate p e) 0 (last p e) f j)
    (funext fun t => slowProduct_comm (freeHeat _ 0 v t) (freeHeat _ 0 w t))

theorem pulseForm_zero (v w : X) : pulseForm p e a 0 v w = 0 := by
  simp [pulseForm,delivered,slowProduct,Q_apply]

theorem freeHeat_linear (ν : ℕ → ℝ) (l t : ℝ) (v w : X) (b : ℝ) :
    freeHeat ν l (v+w) t = freeHeat ν l v t + freeHeat ν l w t ∧
    freeHeat ν l (b • v) t = b • freeHeat ν l v t :=
  ⟨(diagonalCL (damping_le ν (t-l))).map_add _ _,(diagonalCL (damping_le ν (t-l))).map_smul _ _⟩

namespace SlowBox
variable (h : SlowBox p e a)
include h

theorem last_nn : 0 ≤ last p e :=
  div_nonneg (mul_nonneg (by norm_num) (h.he.1.trans_le h.he.2).le) h.he.1.le

theorem integrable (v w : X) (j : ℕ) : IntervalIntegrable (fun t =>
    Real.exp (slowRate p e j*(t-0)) * slowProduct p pde a
      (freeHeat (slowRate p e) 0 v t) (freeHeat (slowRate p e) 0 w t) j)
      volume 0 (last p e) := by
  have hc (v : X) := (freeHeat_flow (slowRate_nonneg p h.he.1.le) h.last_nn v).cont
  exact ((show Continuous (fun t => Real.exp (slowRate p e j*(t-0))) by fun_prop).continuousOn.mul
    ((coeffCL j).continuous.comp_continuousOn
      (slowProduct_cont h.hh h.hL pde a (hc v) (hc w)))).intervalIntegrable_of_Icc h.last_nn

theorem form_add (j : ℕ) (v w x : X) :
    pulseForm p e a j (v+w) x = pulseForm p e a j v x + pulseForm p e a j w x := by
  simp only [pulseForm,delivered,(freeHeat_linear _ _ _ v w 0).1,slowProduct_add h.hh h.hL,
    lp.coeFn_add,Pi.add_apply,mul_add]
  exact intervalIntegral.integral_add (h.integrable _ _ _) (h.integrable _ _ _)

theorem form_smul (j : ℕ) (v w : X) (b : ℝ) :
    pulseForm p e a j v (b • w) = b*pulseForm p e a j v w := by
  simp only [pulseForm,delivered,(freeHeat_linear _ _ _ w 0 b).2,slowProduct_scale h.hh h.hL,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [mul_left_comm]

end SlowBox

end FoldManifolds
