module
public import Solution.Bend.Fast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initial data for the quotient of label columns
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

theorem QuadLaunch.initial (g : QuadLaunch p d₀ n K b C M δ N e a u φ κ₀ c) :
    rootPath p n e φ κ₀ c (past p e) = plainSeed p n (φ (past p e)) κ₀ c :=
  (g.launch.solution g.force g.branch _ g.label).1


namespace Along
variable (g : Along p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
include g

theorem start_field :
    pathDiff p n e φ κ₀ c v₀ d (past p e) =
      d⁻¹ • pt (baseDev p n κ₀ (shiftBy c d v₀) - baseDev p n κ₀ c)
        (ext (clip n (shiftBy c d v₀)) - ext (clip n c)) := by
  rw [pathDiff,g.shifted.initial,g.initial]
  congr 1
  apply pt_ext
  · simp only [plainSeed,WithLp.sub_fst,pt_fst,baseDev,add_sub_add_right_eq_sub,
      sub_sub_sub_cancel_right]
  · rfl

theorem start_derivative (v : W) :
    bendFast p n e φ κ₀ c v₀ d v (past p e) =
      d⁻¹ • (entryColumn p n κ₀ (shiftBy c d v₀) v - entryColumn p n κ₀ c v) := by
  rw [bendFast,colDiff_apply,g.shifted.seed,g.seed]
  rfl

end Along

end FoldManifolds

