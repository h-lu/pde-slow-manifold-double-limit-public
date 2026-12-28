module
public import Solution.TurnGain.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pulse tolerance at the scale of the least gain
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

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}

theorem turn_residual (g : ForceJets p l K b C M) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hU : Moderate p U) (hD : D₃ ∈ Ioc 0 (Real.exp (-1))) (N : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      sameCost p l b C M N e (U e)*pulseError p e (drive p D₃ e)*swingPrice p e*
        turnFactor p e ≤ e/32 := by
  have h₀ := (((hU.same g hB N).mul (Moderate.swing g.order hB)).mul
    (Moderate.turn g.order hB)).mul (Moderate.reciprocal hB)
  filter_upwards [h₀.pulse_error g hB hπ hD (by norm_num : (0:ℝ) < 1/32),
    self_mem_nhdsWithin] with e hx he
  have hp : 0 < e := he
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hp] at hx
  linarith only [hx]

theorem rotation_budget (g : ForceJets p l K b C M) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hb : 0 < p.b) (hU : Moderate p U) (hD : D₃ ∈ Ioc 0 (Real.exp (-1)))
    (hσ : σ ∈ Ioc 0 (p.b/20)) (N δ c : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), RotationBudget p l b C M N δ e (Real.exp (c/e)) (expM p e (-σ))
      (U e) (drive p D₃ e) := by
  filter_upwards [turn_window g hπ hB hσ.1 δ c,turn_clock g hπ hB hb hU hσ.2 N,
    turn_rank g hπ hB hb hU N c,turn_residual g hπ hB hU hD N] with e h₀ h₁ h₂ h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

end FoldManifolds

