module
public import Solution.BendRatio.Finish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The transverse part of the strong output after matching the terminal mean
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

def bendWait (p : Data) : ℝ := 1+riseLength p+riseLength p

theorem bendWait_pos (p : Data) : 0 < bendWait p := by unfold bendWait; positivity


namespace Accurate
variable (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
include g

variable (hy : Principal p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c)) y)
include hy

theorem complement (hu : past p e + bendWait p ≤ u) (v : W) :
    let x := bendFast p n e φ κ₀ c v₀ d v
    Real.exp (1/5*(u-past p e))*‖x u-terminalRatio x y u • y u‖ ≤
      riseCost p*(bendResponse p*grain p e*‖v‖) := by
  refine hy.complement (g.fast_law v) ⟨by norm_num,by norm_num⟩
    (source_nn p e v) (fun _ ht => g.source v (.inl rfl) ht)
    (r := past p e+1+riseLength p) ?_ ?_ (g.response v) ?_
  · linarith [Nat.cast_nonneg (α := ℝ) (riseLength p)]
  · unfold bendWait at hu
    linarith
  intro t ht
  have hh : t ∈ Icc (past p e) u :=
    ⟨by linarith [ht.1,Nat.cast_nonneg (α := ℝ) (riseLength p)],ht.2⟩
  exact (g.source v (.inr ⟨rfl,ht.1⟩) hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right g.quad.response_large (grain_pos p e).le) (norm_nonneg _))

end Accurate

end FoldManifolds

