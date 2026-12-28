module
public import Solution.HighColumns.Case
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A difference quotient on the common finite block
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

theorem derivative_at_step (L₀ L₁ : W →L[ℝ] E) (x y z w : E) (ha : 0 < a)
    (h₀ : ‖x-y-L₀ (a • u)‖ ≤ D₀*a^2) (h₁ : ‖z-w-L₁ (a • u)‖ ≤ D₀*a^2)
    (hx : ‖x-z‖ ≤ D₁*a^2) (hy : ‖y-w‖ ≤ D₁*a^2) :
    ‖L₀ u - L₁ u‖ ≤ 2*(D₀+D₁)*a := by
  have hc : ‖x-y-(z-w)‖ ≤ D₁*a^2 + D₁*a^2 := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add hx hy)
  have he := (norm_sub_le (x-y-L₀ (a • u)) (z-w-L₁ (a • u))).trans (add_le_add h₀ h₁)
  rw [sub_sub_sub_comm,norm_sub_rev] at he
  have hh := (norm_le_norm_sub_add _ _).trans (add_le_add he hc)
  rw [map_smul,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg ha.le] at hh
  exact (mul_le_mul_iff_right₀ ha).mp (hh.trans_eq (by ring))

theorem normalized_direction (u : W) (hu : u ≠ 0) :
    ∃ v : W, ‖v‖ = 1 ∧ (∀ n, clip n u = u → clip n v = v) ∧ ‖u‖ • v = u := by
  have hp := norm_pos_iff.mpr hu
  refine ⟨‖u‖⁻¹ • u,?_,fun n hn => ?_,smul_inv_smul₀ hp.ne' _⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  · exact ((clipCL n).map_smul _ _).trans (congrArg (‖u‖⁻¹ • ·) hn)

theorem low_move (hu : low p e u = u) (hv : low p e u' = u') (s : ℝ) :
    low p e (u + s • u') = u + s • u' := by
  change clipCL (J p e) _ = _
  rw [map_add,map_smul]
  change low p e u+s • low p e u' = _
  rw [hu,hv]

end FoldManifolds

