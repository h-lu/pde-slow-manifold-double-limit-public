module
public import Solution.CenterCost.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From first variation to a bound by the low observed slow block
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

theorem rate_le (v : W)
    (hm : e^2*|rowSlope n m₀ c v| ≤ |penaltySlope p n m e a φ κ₀ m₀ c c₀ v|) :
    e^2*|rowSlope n m₀ c v| ≤
      4*Real.exp (A₀*(m₀.τ c-past p e))*‖P m (quadSlow p n e φ κ₀ c v (m₀.τ c))‖ := by
  linarith only [hm,g.penalty v]

theorem normal (hi : ‖c‖ < R) (hv : low p e v₀ = v₀) :
    e^2*|quadFast p n e φ κ₀ c v₀ (m₀.τ c) 0| ≤
      4*Real.exp (A₀*(m₀.τ c-past p e))*‖P m (quadSlow p n e φ κ₀ c v₀ (m₀.τ c))‖ := by
  have ht := g.contact g.site hv
  rw [show quadFast p n e φ κ₀ c v₀ (m₀.τ c) 0 = - (rowSlope n m₀ c v₀ *
      aMean (stoppedSpeed p n e m₀ c)) by linarith only [ht],abs_neg,abs_mul,
    abs_of_pos (g.transverse.trans_le (g.speed_lower g.site))]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
    (g.fast_speed g.site)) (sq_nonneg _)).trans (g.rate_le _ ?_)
  rw [← abs_of_nonneg (sq_nonneg e),← abs_mul,
    show e^2 * rowSlope n m₀ c v₀ = -penaltySlope p n m e a φ κ₀ m₀ c c₀ v₀ by
      linarith only [g.critical hi hv],abs_neg]

theorem out_upper (hv : Outward p e R m c v₀) (hd : 0 < rowSlope n m₀ c v₀) :
    e^2*rowSlope n m₀ c v₀ ≤ 4*bandFactor p e A₀*(leakSize p e a*‖v₀‖) := by
  have hr := g.rate_le v₀ (by
    rw [abs_of_pos hd]
    linarith only [g.outward hv.low hv.outward,
      neg_le_abs (penaltySlope p n m e a φ κ₀ m₀ c c₀ v₀)])
  rw [abs_of_pos hd] at hr
  have ht := g.step g.site
  have hh := (g.track g.site).high_leak (clip_low g.rank hv.low)
    (i := p.h) ⟨by linarith [g.quad.hh],le_rfl⟩ hv.high (right_mem_Icc.mpr ht.1.le)
  rw [lower_self,lower_self,norm_ext] at hh
  exact hr.trans (mul_le_mul (mul_le_mul_of_nonneg_left (bandFactor_bound
    (by norm_num [A₀]) ht.2.le) (by norm_num)) (hh.trans (mul_le_mul_of_nonneg_right
      (g.box.leak_up ht.2.le) (norm_nonneg _))) (norm_nonneg _)
      (mul_nonneg (by norm_num) (bandFactor_pos _ _ _).le))

end CenterFit

end FoldManifolds

