module
public import Solution.BendDetector.Lower
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The full comparison map with the clock column held fixed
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
variable {L₁ : E →L[ℝ] ℝ} {P₃ P₄ : Col} {v₆ v₇ : D}

def bentMap (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical)
    (c c' : W) (u : ℝ) (P₁ : Col) : Col :=
  P₁ + (rootCol p n e φ κ₀ u c' - rootCol p n e φ κ₀ u c) ∘L labelPart p e

theorem bentMap_finite (hd : d ≠ 0) (v : D) :
    bentMap p n e φ κ₀ c (shiftBy c d v₀) u P₁ v =
      P₁ v + d • colDiff p n e φ κ₀ c v₀ d u (labelPart p e v) := by
  rw [colDiff_apply,smul_inv_smul₀ hd]
  rfl

theorem bentMap_time (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical)
    (c c' : W) (u : ℝ) (P₁ : Col) :
    bentMap p n e φ κ₀ c c' u P₁ (par 1 0) = P₁ (par 1 0) := by
  have hv : labelPart p e (par 1 0) = 0 := clip_zero _
  rw [bentMap,add_apply,ContinuousLinearMap.comp_apply,hv,map_zero,add_zero]

theorem HeatBasis.bent_label (h : HeatBasis p n e E₀ φ κ₀ u c P₁) (c' v : W) :
    bentMap p n e φ κ₀ c c' u P₁ (par 0 v) =
      rootCol p n e φ κ₀ u c' (low p e v) + slowAxis (v-low p e v) := by
  rw [bentMap,add_apply,ContinuousLinearMap.comp_apply,sub_apply,h.leaf]
  rw [show labelPart p e (par 0 v) = low p e v from rfl]
  abel

end FoldManifolds

