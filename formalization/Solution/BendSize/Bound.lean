module
public import Solution.BendSize.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The ideal quadratic forcing has the same scale at entry and after smoothing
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

def idealSize (p : Data) := 1220*productScale p*pulseEnvelope p

theorem idealSize_nn (p : Data) : 0 ≤ idealSize p := by
  have := productScale_nonneg p
  have : 0 < pulseEnvelope p := by linarith [envelope_ge p]
  unfold idealSize
  positivity


namespace FastDirection
variable (g : FastDirection p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀)
include g

theorem ideal (v : W) (hi : BendOrder p e i t) (ht : t ∈ Icc (past p e) u) :
    ‖roll p i (1/5) (past p e) (bendIdeal p n e φ κ₀ c v₀ v) t‖ ≤
      idealSize p*grain p e*‖v‖ := by
  have hh := hi.mem g.quad.hh
  have hf := g.mixed_fast v hi ht
  have hs := g.mixed_slow v hi ht
  have hp := productScale_nonneg p
  rw [roll_norm hh.2,bendIdeal]
  refine (mul_le_mul_of_nonneg_left (g.quad.bend_bound hh _ _ _) (Real.exp_pos _).le).trans ?_
  unfold quadFast at hf
  unfold quadSlow at hs
  unfold idealSize
  linarith only [mul_le_mul_of_nonneg_left hf hp,mul_le_mul_of_nonneg_left hs hp]

end FastDirection

structure Accurate (p : Data) (d₀ n : ℕ) (K b C M δ N e a u R A D₀ : ℝ) (φ : ℝ → ℝ)
    (κ₀ : Critical) (c v₀ : W) (d : ℝ) : Prop extends
    Along p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d where
  error : bandFactor p e (2/5)*bendError p d₀ b C M N e a d ≤ grain p e/1000

end FoldManifolds
