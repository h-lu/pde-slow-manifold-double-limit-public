module
public import Solution.PhysicalTurn.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing relative errors measured in different images
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}

theorem turn_transfer (he : e ∈ Ioc 0 1)
    (hQ : ∀ x : D, e*|x.fst| ≤ ‖Q x‖)
    (hc : ‖P (par 1 0)-Q (par 1 0)‖ ≤ e^2/32)
    (hf : ∀ x : D, ‖P (par 0 x.snd)-Q (par 0 x.snd)‖ ≤ e/16*‖P x‖ + e/32*‖Q x‖)
    (hb : Beside (20*e^9) P' Q) (ht : 20*e^9 ≤ e/32) : Beside e P' P := by
  intro x
  have h₀ := he.1
  have h₁ : ‖P x-Q x‖ ≤ e/16*‖P x‖ + e/16*‖Q x‖ := by
    conv_lhs => rw [par_split x,map_add,map_smul,map_add,map_smul,add_sub_add_comm,← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    linarith only [hf x,mul_le_mul_of_nonneg_left hc (abs_nonneg x.fst),
      mul_le_mul_of_nonneg_left (hQ x) h₀.le]
  rw [norm_sub_rev] at h₁
  have h₂ : ‖Q x‖ ≤ 2*‖P x‖ := by
    linarith only [h₁,norm_le_norm_sub_add (Q x) (P x),
      mul_le_of_le_one_left (norm_nonneg (Q x)) he.2,
      mul_le_of_le_one_left (norm_nonneg (P x)) he.2,norm_nonneg (P x)]
  linarith only [norm_sub_le_norm_sub_add_norm_sub (P' x) (Q x) (P x),h₁,
    (hb x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)),
    mul_le_mul_of_nonneg_left h₂ h₀.le,mul_nonneg h₀.le (norm_nonneg (P x))]

end FoldManifolds

