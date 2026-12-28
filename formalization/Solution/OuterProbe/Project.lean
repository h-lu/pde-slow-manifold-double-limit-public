module
public import Solution.QuadSign.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality of the moving frequency prefix and its complement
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

theorem P_orthogonal (m : ℕ) (w : X) : inner ℝ w (P m w) = ‖P m w‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  apply HasSum.unique (coord_inner w _)
  exact (coord_inner _ _).congr_fun fun j => by
    by_cases hj : keeps m j <;> simp [P_apply,hj]

theorem prefix_square (m : ℕ) (v : X) :
    ‖v - P m v‖^2 = ‖v‖^2 - ‖P m v‖^2 := by
  rw [norm_sub_sq_real,P_orthogonal]
  ring

theorem prefix_tail_le (m : ℕ) (v : X) : ‖v - P m v‖ ≤ ‖v‖ := by
  nlinarith only [prefix_square m v,sq_nonneg ‖P m v‖,norm_nonneg v,norm_nonneg (v-P m v)]

theorem prefix_inner (m : ℕ) (v : X) :
    inner ℝ v (v - P m v) = ‖v‖^2 - ‖P m v‖^2 := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,P_orthogonal]

theorem tail_lower (h : P m w = 0) (hi : i ≤ p.h) : P m (lower p i w) = 0 := by
  rw [← lower_P p hi,h,lower_zero p hi]

theorem lower_mean (hi : i ≤ p.h) (w : X) : lower p i w 0 = w 0 := by
  rw [lower_coord p hi,q_zero,Real.one_rpow,one_mul]

end FoldManifolds

