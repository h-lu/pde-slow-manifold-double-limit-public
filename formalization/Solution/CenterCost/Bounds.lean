module
public import Solution.CenterCost.Critical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exclusion of all boundary minimizers for the fixed feedback strength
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
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}

structure CenterCosts (p : Data) (e a R η : ℝ) : Prop where
  close : 3*p.b*e ≤ (η/2)^2
  recover : bandFactor p e A₀ * leakSize p e a * R ≤ η/2
  absorb : 4 * bandFactor p e A₀ * fieldLeak p a ≤ e^2
  small : bandFactor p e (1/100) * leakSize p e a ≤ 1
  load : fieldLeak p a ≤ 1
  leak : 8 * bandFactor p e (1/100) * bandFactor p e A₀ * leakSize p e a *
    (q p (J p e))^p.h * R < e^2*R^2

theorem CenterFit.inside (g : CenterFit p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c c₀)
    (hs : entryLoss p*R ≤ 1/24) (hf : CenterCosts p e a R η) : ‖c‖ < R := by
  by_contra! hn
  obtain ⟨v,hv,hv'⟩ := outward_exists (by linarith [g.quad.hh]) g.quad.posR g.site.1
    (le_antisymm g.site.2 hn) g.short
  obtain ⟨hd,hl⟩ := g.outward_rate hv hs hf.small
  have hu := g.out_upper hv hd
  have he := g.box.leak_nn
  have h₁ := bandFactor_pos p e (1/100)
  have h₂ := bandFactor_pos p e A₀
  have hbound := hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv' he)
    (mul_nonneg (by norm_num) h₂.le))
  have hh := mul_le_mul_of_nonneg_left hbound (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₁.le)
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg e),hh,hf.leak]

end FoldManifolds

