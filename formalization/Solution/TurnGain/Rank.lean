module
public import Solution.TurnGain.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform control of the thermal factor in the rank residual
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

theorem turn_rank (g : ForceJets p l K b C M) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hb : 0 < p.b) (hU : Moderate p U) (N c : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ s ≤ last p e,
      sameCost p l b C M N e (U e)*expM p e (-(4*p.b))*
      (thermalFactor p (forceLip p l b C) e s*unitPrice e (Real.exp (c/e)))*
        turnFactor p e ≤ e/32 := by
  have h₀ := ((Moderate.const hB 32).mul
    ((hU.same g hB N).mul ((Moderate.unit_price hB (Moderate.exp hB c)).mul
      (Moderate.turn g.order hB)))).absolute
  have hh : 0 < p.b/6 := by positivity
  filter_upwards [thermal_costs g.order hπ hB hh g.lip_nonneg (3*p.b),
    h₀.to_pow hπ hB (half_pos hb) 1,self_mem_nhdsWithin] with e ht hx he s hs
  have hp : 0 < e := he
  have h₁ : e*s ≤ 3*p.b := (le_div_iff₀' hp).mp hs
  have h₂ := mul_le_mul_of_nonneg_left (ht s (by linarith)) (expM_pos p e (-(4*p.b))).le
  rw [expM_mul,show -(4*p.b)+(3*p.b+3*(p.b/6)) = -(p.b/2) by ring] at h₂
  rw [pow_one] at hx
  have h₃ := (mul_le_mul (le_abs_self _) h₂
    (mul_nonneg (expM_pos _ _ _).le (thermalFactor_pos ..).le) (abs_nonneg _)).trans hx
  linarith only [h₃]

end FoldManifolds

