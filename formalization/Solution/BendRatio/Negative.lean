module
public import Solution.BendRatio.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A strict negative mean persists after the small feedback correction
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

structure BendSpace (p : Data) (R D₀ : ℝ) : Prop where
  tiny : D₀ ∈ Ioc 0 1
  pulse : D₀*pulseSize p ≤ 1/1000
  entry : entryLoss p*R ≤ D₀/8000
  mean : 6*R*bendInitial p ≤ 1/10
  drift : 24*R*bendResponse p ≤ 1/100

theorem BendSpace.loss (h : BendSpace p R D₀) : entryLoss p*R ≤ 1/24 :=
  h.entry.trans (by linarith [h.tiny.2])


namespace Accurate
variable (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
include g

theorem initial_negative (hr : BendSpace p R D₀) :
    entryGap p * bendFast p n e φ κ₀ c v₀ d v₀ (past p e) 0 ≤ -(4/5)*grain p e := by
  have ha := (abs_le.mp (EntryRow.mean g.quad (g.start_law v₀))).2
  have hi := (g.entry_size v₀).trans (mul_le_of_le_one_right
    (mul_nonneg g.quad.initial_pos.le (grain_pos _ _).le) g.upper)
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left g.dev_size zero_le_two)
    hi (norm_nonneg _) (by linarith [g.orbit.step.posR])
  linarith only [ha,h₁,g.diagonal_entry hr.pulse,
    mul_le_mul_of_nonneg_right hr.mean (grain_pos p e).le]

end Accurate

end FoldManifolds

