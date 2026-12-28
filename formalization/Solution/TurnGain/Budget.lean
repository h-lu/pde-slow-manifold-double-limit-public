module
public import Solution.TurnGain.Factor
public import Solution.PacketBand.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separate tolerances for rank truncation and residual packet error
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

structure RotationBudget (p : Data) (l : ℕ) (b C M N δ e E₀ a D₀ D₁ : ℝ) : Prop extends
    TurnWindow p l b C δ e E₀ a where
  clock : ∀ r : ℝ, 0 ≤ r → r ≤ expM p e (-(p.b/2)) → sameCost p l b C M N e D₀*r ≤ a^3
  rank : ∀ s ≤ last p e, sameCost p l b C M N e D₀*expM p e (-(4*p.b))*
    (thermalFactor p (forceLip p l b C) e s*unitPrice e E₀)*turnFactor p e ≤ e/32
  residual : sameCost p l b C M N e D₀*pulseError p e D₁*swingPrice p e*turnFactor p e ≤ e/32

theorem turn_clock (g : ForceJets p l K b C M) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hb : 0 < p.b) (hU : Moderate p U) (hσ : σ ≤ p.b/20) (N : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ r : ℝ, 0 ≤ r → r ≤ expM p e (-(p.b/2)) →
      sameCost p l b C M N e (U e)*r ≤ expM p e (-σ)^3 := by
  filter_upwards [(hU.same g hB N).reserve hB hπ (show 0 < p.b/4 by positivity)] with e he r hr hh
  rw [expM_pow]
  convert he (a:=3*σ) (by linarith) hh hr using 2
  norm_num

end FoldManifolds
