module
public import Solution.Regularity.Spatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Damping of the initial rows at a fixed positive diffusion age
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z : Path} {w : E}

theorem age_damping (ha : 0 < a) (ht : a ≤ e*(t-τ)) (hμ : 0 ≤ c) :
    c * Real.exp (-(e*c)*(t-τ)) ≤ 1/a := by
  rw [le_div_iff₀ ha,neg_mul,Real.exp_neg,mul_right_comm,mul_inv_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left ht hμ,Real.add_one_le_exp (e*c*(t-τ))]

theorem Heat.age {X G : ℝ → ℝ} (h : Heat (e*c) τ u X G) (ha : 0 < a) (he : 0 < e)
    (hμ : 0 < c) (ht : t ∈ Icc τ u) (hs : a ≤ e*(t-τ))
    (hx : |X τ| ≤ D₀) (h₁ : 0 ≤ D₁) (hf : ∀ r ∈ Icc τ t, |G r| ≤ e*D₁) :
    c*|X t| ≤ D₀/a+D₁ := by
  rw [h _ ht]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hμ.le).trans ?_
  rw [mul_add,abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc]
  refine add_le_add ((mul_le_mul (age_damping ha hs hμ.le) hx (abs_nonneg _)
    (by positivity)).trans_eq (by ring)) ?_
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_integral_decaying (mul_pos he hμ)
    (mul_nonneg he.le h₁) ?_) hμ.le).trans_eq ?_
  · intro r hr
    rw [uIcc_of_le ht.1] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr hr.2),Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hf _ hr) (Real.exp_pos _).le
  · field_simp

namespace Diffusion
variable (h : Diffusion (fun j => e*μ p j) τ u f g)
include h

theorem row_age (hL : 0 < p.L) (ha : 0 < a) (he : 0 < e) (ht : t ∈ Icc τ u)
    (hs : a ≤ e*(t-τ)) (hx : |f τ j| ≤ D₀) (h₁ : 0 ≤ D₁)
    (hg : ∀ r ∈ Icc τ t, |g r j| ≤ e*D₁) : μ p j*|f t j| ≤ D₀/a+D₁ := by
  rcases j.eq_zero_or_pos with h₀|h₀
  · rw [h₀,μ_zero,zero_mul]
    exact add_nonneg (div_nonneg ((abs_nonneg _).trans hx) ha.le) h₁
  have hh : Heat (e*μ p j) τ u (fun r => f r j) (fun r => g r j) :=
    heat_of_ode ((coeffCL j).continuous.comp_continuousOn h.cont)
      ((coeffCL j).continuous.comp_continuousOn h.load) (fun r hr => h.ode r hr j)
  exact hh.age ha he (μ_pos p hL h₀) ht hs hx h₁ hg

theorem smooth (hL : 0 < p.L) (ha : 0 < a) (he : 0 < e) (ht : t ∈ Icc τ u)
    (hs : a ≤ e*(t-τ)) (hx : ‖f τ‖ ≤ D₀) (hy : ‖f t‖ ≤ D₀) (h₁ : 0 ≤ D₁)
    (hg : ∀ r ∈ Icc τ t, ‖g r‖ ≤ e*D₁) : RowSmooth p (D₀+(D₀/a+D₁)) (f t) := by
  intro j
  rw [q,add_mul,one_mul]
  exact add_le_add ((coord_le _ _).trans hy) (h.row_age hL ha he ht hs
    ((coord_le _ _).trans hx) h₁ (fun _ hr => (coord_le _ _).trans (hg _ hr)))

end Diffusion

end FoldManifolds
