module
public import Solution.BendError.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The forcing of the slow difference retains a factor of the flat feedback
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

namespace Along
variable (g : Along p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
include g

theorem feedback_bound (v : W) (ht : t ∈ Icc (past p e) u) :
    ‖slowBend p n e a φ κ₀ c v₀ d v t‖ ≤
      4*a*productScale p*freeCost p d₀ b C e*‖v‖ := by
  have hi : ‖(pathDiff p n e φ κ₀ c v₀ d t).snd‖ ≤ freeCost p d₀ b C e :=
    (WithLp.norm_snd_le _ _).trans (g.path_bound ht)
  have h₀ := g.root.free_pos d₀ b C e
  have ha := g.slow.ha
  have hp := productScale_nonneg p
  refine (slowProduct_norm g.quad.hh g.quad.length ha _ _).trans ?_
  rw [fastSlope_norm]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi zero_le_two)
    (mul_nonneg ha hp)) (g.shifted.slow_strong v ht) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem linear_bound (t : ℝ) (ht : t ∈ Icc (past p e) u) (x : X) :
    ‖slowProduct p n a (fastSlope (restoreSlow p e
      (sPart (rootPath p n e φ κ₀ c)) t)) x‖ ≤ feedbackLip p a*‖x‖ :=
  (slowProduct_norm g.quad.hh g.quad.length g.slow.ha _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((g.slow_eq 0).bound t ht)
      (mul_nonneg g.slow.ha (productScale_nonneg p))) (norm_nonneg _))

end Along

end FoldManifolds

