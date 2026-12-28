module
public import Solution.SmallRoll.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed forward and backward control with the terminal vector as data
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


def backRows (p : Data) (e : ℝ) (j : ℕ) := slowRate p e j ≤ bulkRate p e

theorem back_edges (p : Data) (e : ℝ) :
    MixedEdges (fun j => slowRate p e j + -bulkRate p e) (backRows p e) := by
  unfold backRows
  exact ⟨fun _ hj => by linarith,fun _ hj => by linarith⟩

theorem SlowLinear.mixed_roll (g : SlowLinear p n e a l u G x)
    (h : SlowBox p e a) (hl : past p e ≤ l) (hu : u ≤ last p e)
    (hi : i ∈ Icc (-p.h) p.h) (ht : t ∈ Icc l u) :
    ‖roll p i (bulkRate p e) l x t‖ ≤ 2*(Real.exp (bulkRate p e*(u-l))*‖x u‖ +
      ‖selectRows (fun j => ¬backRows p e j) (lower p i (x l))‖) := by
  have h₁ := (g.ode.roll hi.2 (bulkRate p e)).absorb_rows (back_edges p e) h.lip
    (h.absorb hl hu) (Area.constant le_rfl l u (a := 0)) (fun r hr => by
      rw [add_zero,roll_norm hi.2,roll_norm hi.2,mul_left_comm (feedbackLip p a)]
      exact mul_le_mul_of_nonneg_left (g.load h hi hr) (Real.exp_pos _).le) t ht
  rw [mul_zero,mul_zero,add_zero,edgeNorm,roll_start] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) zero_le_two)
  refine (selectRows_norm _ _).trans ?_
  rw [roll_norm hi.2]
  exact mul_le_mul_of_nonneg_left (norm_lower_le _ hi.2 _) (Real.exp_pos _).le

end FoldManifolds

