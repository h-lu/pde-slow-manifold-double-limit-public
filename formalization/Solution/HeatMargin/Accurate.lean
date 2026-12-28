module
public import Solution.HeatMargin.Late
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Checking all scalar hypotheses of the two tangent tests
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {σ θ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}

variable {U₀ V₀' : ℝ} {l₀ : ℕ}
namespace MarginCosts
variable (h : MarginCosts p l b C M N δ e E₀ D₀ θ σ c r)
include h

theorem estimates (hE : 0 ≤ E₀) (h₀ : 0 ≤ D₁) (hd : D₁ ≤ expM p e (-θ-9*σ))
    (ht : e*t ≤ θ+σ) : accurate p l b C M N D₁ e E₀ D₀ (expM p e (-σ)) t := by
  refine ⟨h.rate,h.cubic h₀ hd,?_⟩
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (h.compensated h₀ hd ht) _) hE).trans ?_
  rw [← one_add_mul,← mul_assoc]
  exact h.quotient

end MarginCosts

end FoldManifolds

