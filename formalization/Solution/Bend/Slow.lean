module
public import Solution.Bend.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The slow difference equation has only a quadratic feedback source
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

def slowBend (p : Data) (n : ℕ) (e a : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W)
    (d : ℝ) (w : W) (t : ℝ) : X :=
  slowProduct p n a (fastSlope (pathDiff p n e φ κ₀ c v d t).snd)
    (quadSlow p n e φ κ₀ (shiftBy c d v) w t)


namespace Along
variable (g : Along p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
include g

theorem slow_law (v : W) :
    Diffusion (slowRate p e) (past p e) u (bendSlow p n e φ κ₀ c v₀ d v)
      (fun t => slowProduct p n a
        (fastSlope (restoreSlow p e (sPart (rootPath p n e φ κ₀ c)) t))
        (bendSlow p n e φ κ₀ c v₀ d v t) + slowBend p n e a φ κ₀ c v₀ d v t) := by
  have h := ((g.shifted.slow_eq v).ode.sub (g.slow_eq v).ode).scaled d⁻¹
  refine h.congr (fun _ _ => rfl) ?_
  intro t _
  symm
  exact g.quad.slow_difference n a d⁻¹ (rootPath p n e φ κ₀ (shiftBy c d v₀) t).snd
    (rootPath p n e φ κ₀ c t).snd (quadSlow p n e φ κ₀ (shiftBy c d v₀) v t)
    (quadSlow p n e φ κ₀ c v t) (clock p e t)

theorem slow_start (v : W) : bendSlow p n e φ κ₀ c v₀ d v (past p e) = 0 := by
  rw [bendSlow,colDiff_apply,g.shifted.seed,g.seed,WithLp.smul_snd,WithLp.sub_snd,
    pt_snd,pt_snd,sub_self,smul_zero]

end Along

end FoldManifolds
