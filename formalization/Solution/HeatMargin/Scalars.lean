module
public import Solution.HeatMargin.Thermal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous smallness estimates independent of rank, label and level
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

variable {C₀ : ℝ}

structure MarginCosts (p : Data) (l : ℕ) (b C M N δ e E₀ D₀ θ σ c r : ℝ) : Prop where
  positive : 0 < e
  slack : 0 < σ
  age : 0 ≤ θ
  decay : 3*σ ≤ 2*c
  scale : expM p e (-σ) ∈ Ioc 0 (1/4)
  rate : rootRate p e (forceLip p l b C)*(2*expM p e (-σ)) ≤ 1
  same : |sameCost p l b C M N e D₀| ≤ expM p e σ
  change : (2+3*lateMove p l b C δ e)*expM p e (-σ) ≤ e^10
  shift : (4*p.r+1)*expM p e (-σ) ≤ r*e
  quotient : E₀*(1+moveCost (forceLip p l b C))*expM p e (-σ) ≤ e^10
  backward : ∀ t, e*t ≤ θ+σ →
    thermalFactor p (forceLip p l b C) e t ≤ expM p e (θ+3*σ)

theorem margin_costs (g : ForceJets p l K b C M) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hU : Moderate p U) (hσ : 0 < σ) (hθ : 0 ≤ θ) (hc : 3*σ ≤ 2*c)
    (hr : 0 < r) (N δ C₀ : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), MarginCosts p l b C M N δ e (Real.exp (C₀/e)) (U e) θ σ c r := by
  have h₀ := (Moderate.root_rate hB _ g.lip_nonneg).mul (Moderate.const hB 2)
  have h₁ := (Moderate.const hB 2).plus
    ((Moderate.const hB 3).mul (Moderate.motion g hB δ)) hB
  have h₂ := Moderate.const hB ((4*p.r+1)/r)
  have h₃ := (Moderate.exp hB C₀).mul (Moderate.const hB (1+moveCost (forceLip p l b C)))
  filter_upwards [self_mem_nhdsWithin,(expM_limit hπ hB hσ).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),h₀.absorb hπ hB hσ,
    (hU.same g hB N).below hπ hB hσ,h₁.to_pow hπ hB hσ 10,h₂.to_pow hπ hB hσ 1,
    h₃.to_pow hπ hB hσ 10,thermal_costs g.order hπ hB hσ g.lip_nonneg θ]
    with e he ha hx hD hmove hshift hq ht
  refine ⟨he,hσ,hθ,hc,⟨expM_pos _ _ _,ha⟩,by rw [← mul_assoc]; exact hx,
    hD,hmove,?_,hq,ht⟩
  rw [div_mul_eq_mul_div,pow_one] at hshift
  exact (div_le_iff₀' hr).mp hshift

end FoldManifolds

