module
public import Solution.BendDetector.Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential room for the rotation after the strict age bound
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

theorem positive_exponent_budget (ha : 0 < a) (K : ℝ) (j : ℕ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), K ≤ e^j * Real.exp (a/e) := by
  have hi := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp (inv_exp_limit ha)
  have h₀ := (hi.const_mul K).eventually
    (ge_mem_nhds (show K*0 < a^j by rw [mul_zero]; positivity))
  filter_upwards [h₀,self_mem_nhdsWithin] with e he he'
  have hp : 0 < e := he'
  change K*((a/e)^j*Real.exp (-(a/e))) ≤ a^j at he
  rw [div_pow,Real.exp_neg,div_eq_mul_inv (a^j),mul_assoc (a^j),
    mul_comm (e^j)⁻¹,← mul_inv_rev,← div_eq_mul_inv,← mul_div_assoc] at he
  apply le_of_mul_le_mul_left _ (pow_pos ha j)
  exact le_trans (le_of_eq (mul_comm _ _)) ((div_le_iff₀ (by positivity)).mp he)

end FoldManifolds
