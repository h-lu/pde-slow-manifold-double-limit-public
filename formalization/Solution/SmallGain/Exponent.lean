module
public import Solution.SmallFast.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allocating the strict excess of slow age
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


theorem excess_fraction (hb : 0 < b) (hD : 0 < D₁) :
    ∃ r ∈ Ioo (0:ℝ) (1/6), ∀ x : ℝ, b+D₁ ≤ x →
      b+D₁/2 ≤ (1-5*r)*x-D₁/8 ∧
      x/4+D₁/8 ≤ (1-5*r)*x-D₁/8 := by
  let r := D₁/(40*(b+D₁))
  have h₀ : r < 1/40 := (div_lt_iff₀ (by positivity : 0 < 40*(b+D₁))).mpr (by linarith)
  have hi : r*(40*(b+D₁)) = D₁ := div_mul_cancel₀ _ (by positivity)
  refine ⟨r,⟨by unfold r; positivity,by linarith⟩,fun x hx => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ 3/4-5*r by linarith)
  constructor <;> linarith

theorem Moderate.reserve (h : Moderate p ψ) (hB : 1 ≤ p.B) (hπ : p.L = Real.pi)
    (hσ : 0 < σ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {a b r : ℝ}, a+σ ≤ b → r ≤ expM p e (-b) →
      0 ≤ r → ψ e*r ≤ expM p e (-a) := by
  filter_upwards [h.below hπ hB hσ] with e he a b r hab hr h₀
  refine (mul_le_mul ((le_abs_self _).trans he) hr h₀ (expM_pos _ _ _).le).trans ?_
  rw [expM_mul]
  exact expM_mono _ _ (by linarith)

theorem bulk_exp (p : Data) (e u : ℝ) :
    Real.exp (bulkRate p e*(u-past p e)) = expM p e (e*(u-past p e)/4) := by
  unfold bulkRate expM
  congr 1
  ring

end FoldManifolds

