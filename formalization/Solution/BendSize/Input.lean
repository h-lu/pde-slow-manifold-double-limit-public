module
public import Solution.BendSize.Late
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairing the fast decaying input with an arbitrary derivative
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
variable {σ₀ ε δ γ κ α β θ η D' P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}
variable {P₁ P₂ : Col} {v₄ v₅ : D} {x₂ x₃ x₄ : E}


variable {W₃ W₄ W₅ W₆ : X} {χ Λ₀ : ℝ} {V₄ V₅ : Path}

theorem rolled_cross (hx : Real.exp (2/5*t)*a ≤ A) (hy : Real.exp (-1/100*t)*b ≤ B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Real.exp (1/5*t)*(a*b) ≤ A*B := by
  refine le_trans ?_ (mul_le_mul hx hy (by positivity) ((by positivity : 0 ≤ _*a).trans hx))
  rw [mul_mul_mul_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg ha hb)


namespace FastDirection
variable (g : FastDirection p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀)
include g

theorem mixed_fast (v : W) (hi : BendOrder p e i t) (ht : t ∈ Icc (past p e) u) :
    Real.exp (1/5*(t-past p e)) * (‖lower p i (quadFast p n e φ κ₀ c v₀ t)‖ *
      ‖quadFast p n e φ κ₀ c v t‖) ≤ pulseEnvelope p*grain p e*(606*‖v‖) := by
  have hf := g.fast_size hi ht
  rw [roll_norm (hi.mem g.quad.hh).2] at hf
  have hv := g.general (i := p.h) ⟨by linarith [g.quad.hh],le_rfl⟩ v ht
  rw [roll_norm le_rfl,lower_self,lower_self,norm_ext] at hv
  exact rolled_cross hf hv (norm_nonneg _) (norm_nonneg _) (sub_nonneg.mpr ht.1)

theorem mixed_slow (v : W) (hi : BendOrder p e i t) (ht : t ∈ Icc (past p e) u) :
    Real.exp (1/5*(t-past p e)) * (‖lower p i (quadSlow p n e φ κ₀ c v₀ t)‖ *
      ‖quadSlow p n e φ κ₀ c v t‖) ≤ pulseEnvelope p*grain p e*(2*‖v‖) := by
  have hf := g.slow_size hi ht
  rw [roll_norm (hi.mem g.quad.hh).2] at hf
  refine rolled_cross hf (le_trans ?_ (g.slow_strong v ht)) (norm_nonneg _) (norm_nonneg _)
    (sub_nonneg.mpr ht.1)
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr ht.1)))

end FastDirection

end FoldManifolds

