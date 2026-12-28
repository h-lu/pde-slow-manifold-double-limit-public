module
public import Solution.BendSize.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constants independent of rank, time and the signed displacement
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

def bendInitial (p : Data) := 2*(idealSize p+1)/entryGap p
def bendResponse (p : Data) := 2*(bendInitial p+102*(idealSize p+1))
def bendRatioBound (p : Data) := bendInitial p + bendResponse p

namespace QuadCase
variable (h : QuadCase p)
include h

theorem initial_pos : 0 < bendInitial p :=
  div_pos (mul_pos zero_lt_two (by linarith [idealSize_nn p])) h.pos

theorem response_large : idealSize p+1 ≤ bendResponse p := by
  unfold bendResponse
  linarith [h.initial_pos,idealSize_nn p]

theorem response_pos : 0 < bendResponse p := (by linarith [idealSize_nn p] : 0 < idealSize p+1).trans_le
  h.response_large

theorem ratio_large : 1 ≤ bendRatioBound p := by
  unfold bendRatioBound
  linarith [h.initial_pos,h.response_large,idealSize_nn p]

end QuadCase

end FoldManifolds

