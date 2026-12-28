module
public import Solution.BendDetector.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A detector of uniform norm from a single near-minimal direction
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

namespace NearUnit
variable (h : NearUnit p n e E₀ φ κ₀ u c P₁ v₄)
  (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c (unitLabel p e v₄) d)
  (hy : Principal p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c)) y)
  (hr : BendSpace p R D₀)
include h g hy hr

theorem detector :
    Detector P₁ (bendProbe p n e φ κ₀ c (unitLabel p e v₄) d u y P₁) (1/2) (bendRatioBound p) := by
  refine ⟨h.split,by norm_num,g.quad.ratio_large,?_,g.probe_follows hy h.split⟩
  let L := bendProbe p n e φ κ₀ c (unitLabel p e v₄) d u y P₁
  have hi := (L.le_opNorm (P₁ v₄)).trans (mul_le_mul_of_nonneg_left h.image (norm_nonneg _))
  have hx : L (P₁ v₄) = leastSize P₁ * readBend p n e φ κ₀ c (unitLabel p e v₄)
      d u y (unitLabel p e v₄) := h.split.bend_probe v₄
  rw [hx,norm_mul,Real.norm_of_nonneg h.split.least_pos.le] at hi
  have h₀ := (le_mul_of_one_le_right h.split.least_pos.le (g.read_lower hy hr)).trans hi
  change 1/2 ≤ ‖L‖
  exact le_of_mul_le_mul_right (by linarith only [h₀]) h.split.least_pos

end NearUnit

end FoldManifolds

