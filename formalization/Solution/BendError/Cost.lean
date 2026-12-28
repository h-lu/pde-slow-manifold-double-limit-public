module
public import Solution.BendError.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlling the two sources of error by moderate factors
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

def slowBendCharge (p : Data) (d₀ : ℕ) (b C e : ℝ) :=
  16*stepLength p e*productScale p*freeCost p d₀ b C e

def bendCharge (p : Data) (d₀ : ℕ) (b C M N e : ℝ) :=
  12*productScale p*freeBend p d₀ b C M N e*freeCost p d₀ b C e

def bendError (p : Data) (d₀ : ℕ) (b C M N e a d : ℝ) :=
  bendCharge p d₀ b C M N e * |d| + 2*slowBendCharge p d₀ b C e*a

namespace Moderate
variable (h : ForceJets p d₀ K b C M) (hB : 1 ≤ p.B)
include h hB

theorem free_cost : Moderate p (freeCost p d₀ b C) := (entry_frequency hB).free h

theorem slow_charge : Moderate p (slowBendCharge p d₀ b C) :=
  (((const hB 16).mul ((entry_frequency hB).length h)).mul
    (const hB (productScale p))).mul (free_cost h hB)

theorem bend_charge (N : ℝ) : Moderate p (bendCharge p d₀ b C M N) :=
  ((const hB (12*productScale p)).mul ((entry_frequency hB).change h N)).mul (free_cost h hB)

end Moderate

namespace QuadLaunch
variable (g : QuadLaunch p d₀ n K b C M δ N e a u φ κ₀ c)
include g

theorem slow_charge_nn : 0 ≤ slowBendCharge p d₀ b C e := by
  unfold slowBendCharge
  have := productScale_nonneg p
  have := g.slow.length
  have := g.root.free_pos d₀ b C e
  positivity

theorem bend_charge_nn : 0 ≤ bendCharge p d₀ b C M N e := by
  unfold bendCharge
  have := productScale_nonneg p
  have := g.root.bend_nn g.force g.launch
  have := g.root.free_pos d₀ b C e
  positivity

theorem slow_charge_le (d : ℝ) : slowBendCharge p d₀ b C e*a ≤ bendError p d₀ b C M N e a d := by
  unfold bendError
  linarith only [mul_nonneg g.bend_charge_nn (abs_nonneg d),mul_nonneg g.slow_charge_nn g.slow.ha]

theorem error_nn (d : ℝ) : 0 ≤ bendError p d₀ b C M N e a d :=
  (mul_nonneg g.slow_charge_nn g.slow.ha).trans (g.slow_charge_le d)

end QuadLaunch

end FoldManifolds
