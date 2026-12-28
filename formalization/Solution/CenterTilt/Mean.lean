module
public import Solution.CenterTilt.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Control of the fast mean by the slow component of a tangent vector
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


def tiltWeight (p : Data) (e t : ℝ) := Real.exp (A₀*(t-past p e))

theorem tiltWeight_ge (ht : past p e ≤ t) : 1 ≤ tiltWeight p e t :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num [A₀]) (sub_nonneg.mpr ht))

theorem tiltWeight_le (ht : t ≤ last p e) : tiltWeight p e t ≤ bandFactor p e A₀ :=
  bandFactor_bound (by norm_num [A₀]) ht

theorem tiltWeight_pos (p : Data) (e t : ℝ) : 0 < tiltWeight p e t := Real.exp_pos _

namespace Located
variable (g : Located p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c)
    (h : HeatBasis p n e E₀ φ κ₀ (m₀.τ c) c P₁)
include g h

theorem fast_control (v : D) :
    e^3 * |aMean (P₁ v)| ≤ 17*tiltWeight p e (m₀.τ c)*‖(P₁ v).snd‖ := by
  have h₀ := g.box.he.1
  have h₁ := tiltWeight_ge (g.step g.site).1.le
  have h₂ := g.critical _ (low_idem p e v.snd)
  have h₃ := mul_le_mul_of_nonneg_left (g.control_head h v)
    (show 0 ≤ 4*tiltWeight p e (m₀.τ c) by linarith)
  have h₄ := mul_le_mul_of_nonneg_left (g.mean_bound h v) (pow_nonneg h₀.le 3)
  have h₅ : e^3 * |v.fst| ≤ tiltWeight p e (m₀.τ c)*‖(P₁ v).snd‖ := by
    rw [pow_succ, mul_assoc]
    exact mul_le_mul ((pow_le_one₀ h₀.le g.box.one).trans h₁) (g.clock_bound h v)
      (by positivity) (by linarith)
  unfold tiltWeight at *
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_left h₂ h₀.le]

end Located

end FoldManifolds

