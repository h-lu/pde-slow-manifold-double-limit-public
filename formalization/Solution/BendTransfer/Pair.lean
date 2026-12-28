module
public import Solution.BendTransfer.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The terminal estimate in both components of the ambient Hilbert space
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

theorem paired (hy : Principal p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c)) y)
    (hu : past p e + bendWait p ≤ u) (v : W) :
    let x := bendFast p n e φ κ₀ c v₀ d' v
    Real.exp (1/5*(u-past p e))*
      ‖colDiff p n e φ κ₀ c v₀ d u v - terminalRatio x y u • pt (y u) 0‖ ≤
      bendRemainder p*grain p e*‖v‖ := by
  intro x
  refine (mul_le_mul_of_nonneg_left (pair_norm_le _) (Real.exp_pos _).le).trans ?_
  rw [WithLp.sub_fst,WithLp.sub_snd,WithLp.smul_fst,WithLp.smul_snd,pt_fst,pt_snd,smul_zero,
    sub_zero,mul_add]
  exact (add_le_add (g.fast_transfer g' hy hu v) (g.slow_terminal v)).trans_eq
    (by unfold bendRemainder; ring)

end Accurate

end FoldManifolds

