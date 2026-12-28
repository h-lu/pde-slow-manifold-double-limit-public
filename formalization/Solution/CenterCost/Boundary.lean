module
public import Solution.CenterCost.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The outward sign forces a large positive stopping-time derivative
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

namespace CenterFit
variable (g : CenterFit p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c c₀)
include g

theorem test (hv : Outward p e R m c v₀) (hs : entryLoss p*R ≤ 1/24)
    (hl : bandFactor p e (1/100) * leakSize p e a ≤ 1) :
    SurfaceTest p d₀ n m K b C M δ N e a (m₀.τ c) R A φ κ₀ c v₀ := by
  have ht := g.step g.site
  refine ⟨g.track g.site,hv,hs,g.cut.fast,by linarith [show (1:ℝ)/100 ≤ A₀ by norm_num [A₀],
    g.cut.lower],?_⟩
  exact (mul_le_mul (bandFactor_bound (by norm_num : (0:ℝ) ≤ 1/100) ht.2.le)
    (g.box.leak_up ht.2.le) (mul_nonneg (by norm_num)
      (mul_nonneg g.box.lip (sub_nonneg.mpr ht.1.le))) (bandFactor_pos _ _ _).le).trans hl

theorem outward_rate (hv : Outward p e R m c v₀) (hs : entryLoss p*R ≤ 1/24)
    (hl : bandFactor p e (1/100) * leakSize p e a ≤ 1) :
    0 < rowSlope n m₀ c v₀ ∧ R^2 ≤ 2 * bandFactor p e (1/100) * rowSlope n m₀ c v₀ := by
  let d := rowSlope n m₀ c v₀
  let s := aMean (stoppedSpeed p n e m₀ c)
  have ht := (g.test hv hs hl).negative
  have hh := g.contact g.site hv.low
  have he : R^2 ≤ 2*Real.exp ((m₀.τ c-past p e)/100)*(d*s) := by
    rw [show d*s = -quadFast p n e φ κ₀ c v₀ (m₀.τ c) 0 by
      unfold d s; linarith only [hh]]
    linarith only [ht]
  have hp : 0 < d*s := pos_of_mul_pos_right ((sq_pos_of_pos g.quad.posR).trans_le he)
    (by positivity)
  have hd : 0 < d := pos_of_mul_pos_left hp (g.transverse.le.trans (g.speed_lower g.site))
  refine ⟨hd,he.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_of_le_one_right hd.le (g.fast_speed g.site)) hp.le
      (mul_nonneg (by norm_num) (bandFactor_pos _ _ _).le))⟩
  rw [show (m₀.τ c-past p e)/100 = 1/100*(m₀.τ c-past p e) by ring]
  exact bandFactor_bound (by norm_num) (g.step g.site).2.le

end CenterFit

end FoldManifolds

