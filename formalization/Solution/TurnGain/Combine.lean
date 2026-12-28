module
public import Solution.TurnGain.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The portion of the leaf error measured against the tilted image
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

theorem RotationBudget.bound (h : RotationBudget p l b C M N δ e E₀ a D₀ D₁)
    (hs : s ≤ last p e) (he : 0 < e) (hL : 0 ≤ sameCost p l b C M N e D₀)
    (hD : 0 ≤ pulseError p e D₁)
    (h₀ : c₀ ≤ expM p e (-(4*p.b))+pulseError p e D₁*(leastSize P*swingPrice p e))
    (hx : r ≤ thermalFactor p (forceLip p l b C) e s*unitPrice e E₀*‖P v₃‖)
    (hy : leastSize P*r ≤ ‖P v₃‖) (hr : 0 ≤ r)
    (hv : ‖P v₃‖ ≤ turnFactor p e*‖P₀ v₃‖) :
    sameCost p l b C M N e D₀*c₀*r ≤ e/16*‖P₀ v₃‖ := by
  let L := sameCost p l b C M N e D₀
  have h₁ := mul_le_mul_of_nonneg_left hx (mul_nonneg hL (expM_pos p e (-(4*p.b))).le)
  have h₂ := mul_le_mul_of_nonneg_left hy
    (mul_nonneg (mul_nonneg hL hD) (swingPrice_pos p he).le)
  have h₃ : L*expM p e (-(4*p.b))*(thermalFactor p (forceLip p l b C) e s*unitPrice e E₀)
      * ‖P v₃‖ ≤ e/32*‖P₀ v₃‖ := by
    have hT := turnFactor_pos p he
    have hw := mul_le_mul_of_nonneg_left hv (show 0 ≤ e/32 by positivity)
    apply le_of_mul_le_mul_left _ hT
    linarith only [hw,mul_le_mul_of_nonneg_right (h.rank s hs) (norm_nonneg (P v₃))]
  have h₄ := mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg hL hD) (swingPrice_pos p he).le)
  unfold L at h₃
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hL) hr,
    h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right h.residual (norm_nonneg (P₀ v₃))]

end FoldManifolds

