module
public import Solution.CenterCost.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance from the minimizing terminal observation to the target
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

structure CenterMin (p : Data) (d₀ n m : ℕ) (K b C M δ N e a H u R A : ℝ)
    (φ : ℝ → ℝ) (κ₀ : Critical) (m₀ : Frame) (c c₀ : W) : Prop extends
    CenterChart p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ where
  site : c ∈ coreBall p e R
  best : IsMinOn (centerCost p n m e m₀ c₀) (coreBall p e R) c
  base : c₀ ∈ coreBall p e R
  target : P m (ext c₀) = ext c₀

namespace CenterMin
variable (g : CenterMin p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c c₀)
include g

theorem ideal :
    ‖recalled p n m e m₀ c₀ - ext c₀‖ ≤ bandFactor p e A₀ * leakSize p e a * R := by
  have hd := g.recovered g.base
  rwa [g.target] at hd

theorem price :
    ‖recalled p n m e m₀ c - ext c₀‖^2 ≤
      3*p.b*e + (bandFactor p e A₀ * leakSize p e a * R)^2 := by
  have hh := g.best g.base
  change centerCost p n m e m₀ c₀ c ≤ centerCost p n m e m₀ c₀ c₀ at hh
  rw [centerCost,centerCost,g.duration_eq g.site,g.duration_eq g.base] at hh
  have ht := (le_div_iff₀ g.box.he.1).mp (g.step g.base).2.le
  linarith only [hh,pow_le_pow_left₀ (norm_nonneg _) g.ideal 2,
    mul_le_mul_of_nonneg_right ht g.box.he.1.le,
    mul_nonneg (sq_nonneg e) (g.time g.site).1.le]

theorem near (hη : 0 < η) (he : 3*p.b*e ≤ (η/2)^2)
    (hl : bandFactor p e A₀ * leakSize p e a * R ≤ η/2) :
    ‖recalled p n m e m₀ c - ext c₀‖ ≤ η ∧ ‖P m (ext c) - ext c₀‖ ≤ 2*η := by
  have hh : ‖recalled p n m e m₀ c - ext c₀‖ ≤ η := by
    have hp := (norm_nonneg _).trans g.ideal
    nlinarith only [g.price,he,pow_le_pow_left₀ hp hl 2,hη]
  refine ⟨hh,?_⟩
  have hi := norm_sub_le_of_le (g.recovered g.site) hh
  rw [sub_sub_sub_cancel_left,norm_sub_rev] at hi
  linarith

end CenterMin

end FoldManifolds

