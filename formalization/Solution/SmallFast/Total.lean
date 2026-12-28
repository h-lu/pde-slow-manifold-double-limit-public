module
public import Solution.SmallFast.After
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small strong response on the whole interval from a small entry and rapid heat decay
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


namespace Falling
variable (g : Falling p d₀ n K b C M δ N e a u R A φ κ₀ c v₀)
include g

theorem strong_fast (hb : 1 ≤ bulkRate p e)
    (hw : (grain p e)⁻¹ ≤ Real.exp (bulkRate p e/2)) (hD : 0 < D₀)
    (h₀ : ‖entryColumn p n κ₀ c v₀‖ ≤ D₀/2000)
    (h₁ : grain p e ≤ D₀/2000) (h₂ : (bulkRate p e)⁻¹ ≤ D₀/2000)
    (ht : t ∈ Icc (past p e) u) :
    ‖roll p p.h (2/5) (past p e) (quadFast p n e φ κ₀ c v₀) t‖ ≤ D₀ := by
  have hf (r) (hr : r ∈ Icc (past p e) u) (hs : r ≤ past p e+1) :
      ‖roll p p.h (2/5) (past p e) (quadFast p n e φ κ₀ c v₀) r‖ ≤ 52*(D₀/2000) := by
    have he : Real.exp (2/5*(r-past p e)) ≤ 2 := by
      have hi := Real.add_one_le_exp (-(2/5*(r-past p e)))
      rw [Real.exp_neg] at hi
      have h₃ : 2⁻¹ ≤ (Real.exp (2/5*(r-past p e)))⁻¹ := by linarith
      exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h₃
    rw [roll_norm le_rfl,lower_self]
    refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
    have hv := g.short_fast (zero_lt_one.trans_le hb) le_rfl hr hs
    rw [div_eq_mul_inv 24] at hv
    linarith
  rcases le_total t (past p e+1) with h|h
  · exact (hf t ht h).trans (by linarith)
  exact (g.late_fast hb hw ht h).trans (by
    linarith only [hf _ ⟨by linarith,h.trans ht.2⟩ le_rfl,h₁,hD])

end Falling

end FoldManifolds

