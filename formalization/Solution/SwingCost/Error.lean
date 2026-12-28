module
public import Solution.SwingCost.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The flat feedback and the label step both satisfy the weighted source tolerance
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

theorem bend_error_small (h : ForceJets p d₀ K b C M) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hσ : 0 < σ) (hD : D₃ ∈ Ioc 0 (Real.exp (-1))) (N : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ d : ℝ, |d| ≤ expM p e (-σ)*(swingPrice p e+1) →
      bandFactor p e (2/5)*bendError p d₀ b C M N e (drive p D₃ e) d ≤ grain p e/1000 := by
  have h₀ := (Moderate.steps h.order hB (by norm_num : (0:ℝ) ≤ 2/5)).mul
    (Moderate.grain_inv hB)
  have h₁ := (h₀.mul (Moderate.bend_charge h hB N)).signed_span h.order hπ hB hσ
    (show (0:ℝ) < 1/2000 by norm_num)
  have h₂ := (h₀.mul ((Moderate.const hB 2).mul (Moderate.slow_charge h hB))).drive_small hB hD
    (show (0:ℝ) < 1/2000 by norm_num)
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with e he he' he₀ d hd
  have hp := drive_pos hB hD.1 he₀
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans he'
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (grain_pos p e))
  rw [← mul_div_assoc,inv_mul_cancel₀ (grain_pos p e).ne',bendError]
  linarith only [he d hd,hh]

end FoldManifolds

