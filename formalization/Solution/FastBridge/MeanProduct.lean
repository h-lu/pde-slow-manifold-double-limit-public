module
public import Solution.FastBridge.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The spatial average as the strong and weak coordinate pairing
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
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}

theorem fastProduct_mean (p : Data) (n : ℕ) (v w : X) :
    fastProduct p n v w 0 = mulX p v w 0 := by
  rw [fastProduct,P_apply,ite_eq_left (show keeps n 0 by unfold keeps pde; omega)]

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem mean_dual (v w : X) :
    mulX p v w 0 = inner ℝ v (lower p (-p.h) w) := by
  rw [mulX_apply p hh hL,q_zero,Real.one_rpow,one_mul]
  have h := hasSum_product_outer p hh hL v w 0
  have he : ∀ j s, basis p j s * field p w s * basis p 0 s =
      field p w s * basis p j s := fun j s => by rw [basis_zero,mul_one,mul_comm]
  simp only [he,integral_field_basis p hh hL,mul_div_cancel_right₀ _ hL.ne'] at h
  refine h.unique ((coord_inner v (lower p (-p.h) w)).congr_fun fun j => ?_)
  rw [lower_coord p (by linarith : -p.h ≤ p.h),coeff,coeff,
    show (-p.h-p.h)/2 = -p.h by ring,show (q p j)^(-p.h) = (q p j)^(-p.h/2)*(q p j)^(-p.h/2) by
      rw [← Real.rpow_add (q_pos _ _),show -p.h/2+ -p.h/2 = -p.h by ring]]
  ring

theorem mean_bound (v w : X) :
    |mulX p v w 0| ≤ ‖v‖ * ‖lower p (-p.h) w‖ := by
  rw [mean_dual hh hL,← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

theorem mean_bound_center (v w : X) :
    |fastProduct p n v w 0 - v 0*w 0| ≤ ‖Q v‖ * ‖lower p (-p.h) w‖ := by
  have hc := mean_bound hh hL (Q v) w
  rw [Q,P_one,mulX_sub_left hh hL,mulX_flat hh hL,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul] at hc
  rw [fastProduct_mean,Q,P_one]
  exact hc

end FoldManifolds
