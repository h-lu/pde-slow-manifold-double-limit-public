module
public import Solution.BendError.Shift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual-order estimates for the mixed quadratic source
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

namespace QuadCase
variable (h : QuadCase p)
include h

theorem bend_bound (hi : i ∈ Icc (-p.h) p.h) (n : ℕ) (w v : E) :
    ‖lower p i (bendLoad p n w v)‖ ≤
      2*productScale p*‖v.fst‖*‖lower p i w.fst‖ +
      4*productScale p*‖v.snd‖*‖lower p i w.snd‖ := by
  rw [bendLoad,fastSlope,fastProduct_smul h.hh h.length,lower_sub p hi.2,
    lower_smul hi.2,lower_smul hi.2]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg zero_le_two,fastProduct_comm]
    exact (mul_le_mul_of_nonneg_left (fastProduct_lower h.hh h.length hi _ _) zero_le_two).trans_eq
      (by ring)
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),fastProduct_comm]
    exact (mul_le_mul_of_nonneg_left (fastProduct_lower h.hh h.length hi _ _)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem bend_size (n : ℕ) (w v : E) :
    ‖bendLoad p n w v‖ ≤ 6*productScale p*‖w‖*‖v‖ := by
  have ht := h.bend_bound (i := p.h) ⟨by linarith [h.hh],le_rfl⟩ n w v
  rw [lower_self,lower_self,lower_self] at ht
  have hs := productScale_nonneg p
  have h₁ := mul_le_mul (WithLp.norm_fst_le _ v) (WithLp.norm_fst_le _ w) (norm_nonneg _)
    (norm_nonneg _)
  have h₂ := mul_le_mul (WithLp.norm_snd_le _ v) (WithLp.norm_snd_le _ w) (norm_nonneg _)
    (norm_nonneg _)
  linarith only [ht,mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_left h₂ hs]

theorem bend_change (n : ℕ) (x y z w : E) :
    bendLoad p n x y - bendLoad p n z w =
      bendLoad p n (x-z) y + bendLoad p n z (y-w) := by
  simp only [bendLoad,fastSlope,WithLp.sub_fst,WithLp.sub_snd,smul_sub,
    fastProduct_sub h.hh h.length,fastProduct_sub_right h.hh h.length]
  abel

end QuadCase

end FoldManifolds

