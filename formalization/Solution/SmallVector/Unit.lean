module
public import Solution.LeastGain.Small
public import Solution.CenterAge.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A unit direction approaching the reciprocal inverse norm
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


def leastSize (P₁ : Col) := ‖dagger P₁‖⁻¹

theorem Split.least_pos (h : Split P₁) : 0 < leastSize P₁ := inv_pos.mpr h.inverse_pos

theorem Split.near_unit (h : Split P₁) :
    ∃ v : D, ‖v‖ = 1 ∧ ‖P₁ v‖ ≤ 2*leastSize P₁ := by
  by_contra! ha
  have hp := h.inverse_pos
  have hh : ‖dagger P₁‖ ≤ ‖dagger P₁‖/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    let v := dagger P₁ x
    by_cases hv : v = 0
    · change ‖v‖ ≤ _
      rw [hv,norm_zero]
      positivity
    have hv' := norm_pos_iff.mpr hv
    have ht : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv'.ne']
    have hi := ha _ ht
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity)] at hi
    have hj : ‖P₁ v‖ ≤ ‖x‖ := h.proj_le x
    have hk := hi.trans_le (mul_le_mul_of_nonneg_left hj (inv_pos.mpr hv').le)
    rw [leastSize,← div_eq_mul_inv,inv_mul_eq_div,div_lt_div_iff₀ hp hv'] at hk
    change ‖v‖ ≤ _
    linarith
  linarith

end FoldManifolds

