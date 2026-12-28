module
public import Solution.BendDetector.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaling a rotation into a signed change of label
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D' P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}
variable {P₁ P₂ : Col} {v₄ v₅ : D} {x₂ x₃ x₄ : E}


variable {W₃ W₄ W₅ W₆ : X} {χ Λ₀ : ℝ} {V₄ V₅ : Path}
variable {d' : ℝ}
variable {L₁ : E →L[ℝ] ℝ} {P₃ P₄ : Col} {v₆ v₇ : D}

def swingStep (p : Data) (e u : ℝ) (P₁ : Col) (y : ℝ → X) (χ : ℝ) :=
  χ * leastSize P₁ * (grain p e)⁻¹ * (y u 0)⁻¹

theorem Principal.swing_ne (hy : Principal p n l u V y) (h : Split P₁) (hχ : χ ≠ 0) :
    swingStep p e u P₁ y χ ≠ 0 := by
  have h₀ := h.least_pos
  have h₁ := grain_pos p e
  have h₂ := hy.positive
  unfold swingStep
  positivity

theorem Principal.swing_bound (hy : Principal p n (past p e) u V y) (h : Split P₁)
    (hχ : |χ| ≤ swingCap p e u) :
    |swingStep p e u P₁ y χ| ≤ leastSize P₁ *
      (swingCap p e u*(grain p e)⁻¹*(2*Real.exp ((u-past p e)/100))) := by
  have h₀ := h.least_pos
  have h₁ := grain_pos p e
  have h₂ := hy.positive
  have h₃ := (abs_nonneg _).trans hχ
  rw [swingStep,abs_mul,abs_mul,abs_mul,abs_of_pos h₀,abs_of_pos (inv_pos.mpr h₁)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ h₀.le)
    (by positivity)) hy.inverse (abs_nonneg _) (by positivity)).trans_eq (by ring)

end FoldManifolds

