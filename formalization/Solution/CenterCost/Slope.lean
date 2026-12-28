module
public import Solution.CenterCost.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing the feedback term in the first variation inequality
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

structure CenterFit (p : Data) (d₀ n m : ℕ) (K b C M δ N e a H u R A : ℝ)
    (φ : ℝ → ℝ) (κ₀ : Critical) (m₀ : Frame) (c c₀ : W) : Prop extends
    CenterMin p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c c₀ where
  close : ‖recalled p n m e m₀ c - ext c₀‖ ≤ 1
  short : ‖P m (ext c)‖ ≤ R/2
  absorb : 4 * bandFactor p e A₀ * fieldLeak p a ≤ e^2

theorem CenterMin.fit (g : CenterMin p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c c₀)
    (h₀ : ‖c₀‖ ≤ R/4) (hη : η ∈ Ioc 0 (R/8)) (he : 3*p.b*e ≤ (η/2)^2)
    (hl : bandFactor p e A₀ * leakSize p e a * R ≤ η/2)
    (hs : 4 * bandFactor p e A₀ * fieldLeak p a ≤ e^2) :
    CenterFit p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c c₀ := by
  obtain ⟨hb,hc⟩ := g.near hη.1 he hl
  refine ⟨g,by linarith [hη.2,g.quad.toQuadSpace.radius],?_,hs⟩
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hc (norm_ext c₀).le).trans ?_)
  linarith [hη.2]

namespace CenterFit
variable (g : CenterFit p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c c₀)
include g

theorem penalty (v : W) :
    |penaltySlope p n m e a φ κ₀ m₀ c c₀ v| ≤
      2 * Real.exp (A₀*(m₀.τ c-past p e)) * ‖P m (quadSlow p n e φ κ₀ c v (m₀.τ c))‖ +
        e^2/2 * |rowSlope n m₀ c v| := by
  rw [penaltySlope,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← Real.norm_eq_abs]
  have ha := (norm_inner_le_norm (𝕜 := ℝ) (recalled p n m e m₀ c - ext c₀)
    (pullHeat p e m (m₀.τ c) (quadSlow p n e φ κ₀ c v (m₀.τ c) +
      rowSlope n m₀ c v • lastLoad p n e a φ κ₀ m₀ c))).trans
    (mul_le_of_le_one_left (norm_nonneg _) g.close)
  have hi := mul_le_mul_of_nonneg_right
    (bandFactor_bound (by norm_num [A₀] : 0 ≤ A₀) (g.step g.site).2.le) g.box.field_nn
  have ht : 4 * Real.exp (A₀*(m₀.τ c-past p e)) * fieldLeak p a ≤ e^2 := by
    linarith only [hi,g.absorb]
  linarith only [ha,g.variation_cut g.site (quadSlow p n e φ κ₀ c v (m₀.τ c))
    (rowSlope n m₀ c v),mul_le_mul_of_nonneg_right ht (abs_nonneg (rowSlope n m₀ c v))]

end CenterFit

end FoldManifolds
