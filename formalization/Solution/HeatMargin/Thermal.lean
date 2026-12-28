module
public import Solution.RankMargin.Defect
public import Solution.HitAge.Maximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Converting the uniform bound on physical ages into a bound on the backward cost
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

theorem thermal_upper (hh : 1/2 < p.h) (he : e ∈ Ioc 0 σ)
    (hL : 0 ≤ L) (ht : e*t ≤ θ+σ)
    (hb : Real.exp (barrierRate p L*(θ+2*σ)/e) ≤ expM p e σ) :
    thermalFactor p L e t ≤ expM p e (θ+3*σ) := by
  have hs : e*(t-past p e) ≤ θ+2*σ := by
    linarith only [ht,he.2,mul_le_mul_of_nonneg_left (past_bounds p hh e).1 he.1.le]
  have h₁ : barrierRate p L*(t-past p e) ≤ barrierRate p L*(θ+2*σ)/e := by
    rw [le_div_iff₀ he.1,mul_assoc,mul_comm _ e]
    exact mul_le_mul_of_nonneg_left hs (hL.trans (barrierRate_le _ hL))
  have h₂ : slowRate p e (J p e-1)*(t-past p e) ≤ (θ+2*σ)*FoldManifolds.M p e := by
    rw [slowRate,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hs (μ_nonneg _ _)
  unfold thermalFactor rootRate expM
  rw [Real.exp_le_exp,add_mul]
  rw [expM,Real.exp_le_exp] at hb
  linarith only [h₂,h₁,hb]

theorem thermal_costs (hh : 1/2 < p.h) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hσ : 0 < σ) (hL : 0 ≤ L) (θ : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t, e*t ≤ θ+σ → thermalFactor p L e t ≤ expM p e (θ+3*σ) := by
  filter_upwards [Ioc_mem_nhdsGT hσ,
    (Moderate.exp hB (barrierRate p L*(θ+2*σ))).below hπ hB hσ] with e he hb t ht
  exact thermal_upper hh he hL ht ((le_abs_self _).trans hb)

end FoldManifolds

