module
public import Solution.BendRatio.Complement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subtracting two forced equations at the same potential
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

theorem EntryRow.sub (h : EntryRow p n w v x₀) (h' : EntryRow p n w y₀ x₁)
    (hq : QuadCase p) : EntryRow p n w (v-y₀) (x₀-x₁) := by
  intro j
  rw [lp.coeFn_sub,Pi.sub_apply,mul_sub,h j,h' j,
    fastProduct_sub_right hq.hh hq.length,sub_add_sub_comm]
  rfl

theorem FastDriven.sub (h : FastDriven p n l u V x f) (h' : FastDriven p n l u V y G)
    (hq : QuadCase p) : FastDriven p n l u V (x-y) (f-G) := by
  refine (Diffusion.sub h h').congr (fun _ _ => rfl) ?_
  intro t _
  simp only [Pi.sub_apply,fastProduct_sub_right hq.hh hq.length,sub_add_sub_comm]

theorem Accurate.budget (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
    (hb : β ≤ 2/5) :
    Real.exp (β*(u-past p e))*bendError p d₀ b C M N e a d ≤ grain p e/1000 := by
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans ?_
    (bandFactor_bound (β := 2/5) (by norm_num) g.stop.2)) (g.error_nn _)) g.error
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr g.stop.1))

end FoldManifolds

