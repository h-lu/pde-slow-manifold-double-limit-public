module
public import Solution.BendError.Launch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Taylor estimate for the true first difference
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

theorem path_bound (ht : t ∈ Icc (past p e) u) :
    ‖pathDiff p n e φ κ₀ c v₀ d t‖ ≤ freeCost p d₀ b C e := by
  rw [pathDiff,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr g.nz),mul_comm |d|]
  exact (g.root.free_value g.force g.launch g.branch _ g.shifted.label g.label
    (Icc_subset_Icc_right g.stop.2 ht)).trans (mul_le_mul_of_nonneg_left (shift_size g.upper _ _)
      (g.root.free_pos _ _ _ _).le)

theorem path_error (ht : t ∈ Icc (past p e) u) :
    ‖pathDiff p n e φ κ₀ c v₀ d t - rootCol p n e φ κ₀ t c v₀‖ ≤
      freeBend p d₀ b C M N e * |d| := by
  have h := g.taylor g.branch g.label g.shifted.label (Icc_subset_Icc_right g.stop.2 ht)
  refine le_of_mul_le_mul_left ?_ (abs_pos.mpr g.nz)
  have h₁ : d • pathDiff p n e φ κ₀ c v₀ d t =
      rootPath p n e φ κ₀ (shiftBy c d v₀) t - rootPath p n e φ κ₀ c t :=
    smul_inv_smul₀ g.nz _
  rw [← Real.norm_eq_abs,← norm_smul,smul_sub,h₁,← map_smul,← shift_delta,Real.norm_eq_abs]
  exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (shift_size g.upper c d) 2) (g.root.bend_nn g.force g.launch)).trans_eq (by ring))

theorem column_error (v : W) (ht : t ∈ Icc (past p e) u) :
    ‖rootCol p n e φ κ₀ t (shiftBy c d v₀) v - rootCol p n e φ κ₀ t c v‖ ≤
      freeBend p d₀ b C M N e * |d| * ‖v‖ := by
  exact (g.root.free_change g.force g.launch g.branch _ g.shifted.label g.label v
    (Icc_subset_Icc_right g.stop.2 ht)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (shift_size g.upper _ _) (g.root.bend_nn g.force g.launch))
      (norm_nonneg _))

end Along

end FoldManifolds

