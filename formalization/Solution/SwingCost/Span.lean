module
public import Solution.SwingCost.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All signed displacements fit under the same uniform estimates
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

theorem Moderate.signed_span (h : Moderate p φ) (hh : 1/2 < p.h) (hπ : p.L = Real.pi)
    (hB : 1 ≤ p.B) (hσ : 0 < σ) (hK : 0 < K) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ d : ℝ, |d| ≤ expM p e (-σ)*(swingPrice p e+1) →
      φ e*|d| ≤ K := by
  have hi := (h.absolute.mul ((Moderate.swing hh hB).plus (Moderate.const hB 1) hB))
  filter_upwards [hi.small_M hπ hB hσ hK] with e he d hd
  exact (mul_le_mul (le_abs_self _) hd (abs_nonneg _) (abs_nonneg _)).trans
    (le_trans (le_of_eq (by ring)) he)

theorem age_wait (hh : 1/2 < p.h) (hb : 0 < p.b) (T : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ u, p.b ≤ e*u → T ≤ u ∧ past p e + T ≤ u := by
  filter_upwards [self_mem_nhdsWithin,tiny_mul T hb] with e he ht u hu
  have hx := le_of_mul_le_mul_right (ht.le.trans (hu.trans_eq (mul_comm _ _))) (show 0 < e from he)
  exact ⟨hx,by linarith [(past_bounds p hh e).2]⟩

end FoldManifolds

