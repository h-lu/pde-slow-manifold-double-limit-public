module
public import Solution.Bend.Start
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The elliptic quotient has exactly the quadratic force of the fast evolution at entry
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

namespace Along
variable (g : Along p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
include g

theorem start_law (v : W) :
    EntryRow p n (baseDev p n κ₀ c) (bendFast p n e φ κ₀ c v₀ d v (past p e))
      (bendAt p n e φ κ₀ c v₀ d v (past p e)) := by
  rw [g.start_derivative,bendAt,g.start_field,g.shifted.seed]
  have h := EntryRow.change g.quad (g.quad.entry_row g.root.toRootDomain g.branch g.label v)
    (g.quad.entry_row g.root.toRootDomain g.branch g.shifted.label v) d⁻¹
  refine Eq.mp (congrArg (EntryRow p n (baseDev p n κ₀ c) _) ?_) h
  simp only [bendLoad,WithLp.smul_fst,WithLp.smul_snd,pt_fst,pt_snd,initialForce,
    fastProduct_smul g.quad.hh g.quad.length,fastProduct_sub g.quad.hh g.quad.length,
    smul_comm (4:ℝ) d⁻¹,smul_sub]
  abel

end Along

end FoldManifolds

