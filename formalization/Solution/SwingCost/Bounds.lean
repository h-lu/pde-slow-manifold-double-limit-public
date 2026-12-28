module
public import Solution.SwingCost.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform error estimate on all admissible displacements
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

theorem swing_bounds (h : ForceJets p d₀ K b C M) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hσ : 0 < σ) (hD : D₃ ∈ Ioc 0 (Real.exp (-1))) (hR : 0 < R) (hr : R < p.r) (N : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {n u c φ κ₀ v₀ d δ A D₀},
      FastDirection p d₀ n K b C M δ N e (drive p D₃ e) u R A D₀ φ κ₀ c v₀ →
      d ≠ 0 → |d| ≤ expM p e (-σ)*(swingPrice p e+1) →
      Accurate p d₀ n K b C M δ N e (drive p D₃ e) u R A D₀ φ κ₀ c v₀ d := by
  filter_upwards [bend_error_small h hπ hB hσ hD N,
    (Moderate.free_cost h hB).signed_span h.order hπ hB hσ hR,
    (Moderate.const hB 1).signed_span h.order hπ hB hσ hR] with
    e he hf h₁ n u c φ κ₀ v₀ d δ A D₀ hg hd hl
  exact ⟨hg.along hr hd (by simpa using h₁ d hl) (hf d hl),he d hl⟩

end FoldManifolds

