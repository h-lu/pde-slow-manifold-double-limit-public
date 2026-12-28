module
public import Solution.BendDetector.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identification of the main term on the full differential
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

theorem Split.swing_identity (h : Split P₁) (v : D) :
    (χ * bendProbe p n e φ κ₀ c v₀ d' u y P₁ (P₁ v)) • principalTip y u =
      swingStep p e u P₁ y χ •
        (terminalRatio (bendFast p n e φ κ₀ c v₀ d' (labelPart p e v)) y u • pt (y u) 0) := by
  have ht : principalTip y u = (y u 0)⁻¹ • pt (y u) 0 := by
    apply pt_ext
    · rfl
    · rw [principalTip,WithLp.smul_snd,pt_snd,pt_snd,smul_zero]
  rw [h.bend_probe,readBend_apply,ht,smul_smul,smul_smul,swingStep]
  congr 1
  ring

theorem Split.swing_remainder (h : Split P₁) (v : D) (hd : d = swingStep p e u P₁ y χ)
    (h₀ : d ≠ 0) :
    ‖bentMap p n e φ κ₀ c (shiftBy c d v₀) u P₁ v -
      (P₁ v + (χ * bendProbe p n e φ κ₀ c v₀ d' u y P₁ (P₁ v)) • principalTip y u)‖ =
      |d| * ‖colDiff p n e φ κ₀ c v₀ d u (labelPart p e v) -
        terminalRatio (bendFast p n e φ κ₀ c v₀ d' (labelPart p e v)) y u • pt (y u) 0‖ := by
  rw [bentMap_finite h₀,h.swing_identity,← hd,add_sub_add_left_eq_sub,← smul_sub,
    norm_smul,Real.norm_eq_abs]

end FoldManifolds

