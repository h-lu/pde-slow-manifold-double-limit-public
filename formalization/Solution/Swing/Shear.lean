module
public import Solution.Swing.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A shear of the complete time and label map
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
variable {d' : ℝ}

namespace Accurate
variable (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
  (g' : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d')
include g g'

theorem swing_fit (hy : Principal p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c)) y)
    (h : Split P₁) (hu : past p e+bendWait p ≤ u) (hs : SwingRoom p e u)
    (hχ : |χ| ≤ swingCap p e u) (hd : d = swingStep p e u P₁ y χ) (v : D) :
    ‖bentMap p n e φ κ₀ c (shiftBy c d v₀) u P₁ v -
      (P₁ v + (χ * bendProbe p n e φ κ₀ c v₀ d' u y P₁ (P₁ v)) • principalTip y u)‖ ≤
      e*normalWidth p e u/8 * ‖P₁ v‖ := by
  rw [h.swing_remainder v hd g.nz]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (1/5*(u-past p e)))
  rw [mul_left_comm]
  have h₀ := hy.rate hs g.quad h hχ v
  rw [← hd] at h₀
  exact (mul_le_mul_of_nonneg_left (g.paired g' hy hu _) (abs_nonneg _)).trans h₀

end Accurate

end FoldManifolds

