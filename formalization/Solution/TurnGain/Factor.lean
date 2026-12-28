module
public import Solution.PhysicalTurn.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost of converting from the base image to the tilted image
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

def turnFactor (p : Data) (e : ℝ) := 90*bandFactor p e A₀*e⁻¹^3

theorem turnFactor_pos (p : Data) (he : 0 < e) : 0 < turnFactor p e := by
  have := bandFactor_pos p e A₀
  unfold turnFactor
  positivity

theorem Moderate.turn (hh : 1/2 < p.h) (hB : 1 ≤ p.B) : Moderate p (turnFactor p) :=
  ((const hB 90).mul (steps hh hB (by norm_num [A₀] : 0 ≤ A₀))).mul ((reciprocal hB).pow 3)

theorem turn_factor (he : e ∈ Ioc 0 1) (ht : t ∈ stepInterval p e)
    (h : P = Q ∨ Rotates p e t P Q) (v : D) : ‖P v‖ ≤ turnFactor p e*‖Q v‖ := by
  have h₁ : normalWidth p e t * ‖P v‖ ≤ 5*‖Q v‖ := by
    rcases h with rfl|⟨_,_,_,_,hs⟩
    · exact mul_le_mul_of_nonneg_right (by linarith [(normalWidth_range he ht.1).2]) (norm_nonneg _)
    · exact hs.source v
  have hp := tiltWeight_pos p e t
  rw [normalWidth,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₁
  apply le_of_mul_le_mul_left _ (pow_pos he.1 3)
  refine h₁.trans ?_
  unfold turnFactor
  rw [inv_pow,← mul_assoc,← mul_assoc,mul_comm (e^3),mul_assoc (90*_),inv_mul_cancel₀ (pow_ne_zero _ he.1.ne'),mul_one]
  linarith only [mul_le_mul_of_nonneg_right (tiltWeight_le ht.2) (norm_nonneg (Q v))]

theorem bent_same (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (κ : Critical)
    (u : W) (s : ℝ) (P : Col) : bentMap p n e A κ u u s P = P := by
  simp [bentMap]

end FoldManifolds
