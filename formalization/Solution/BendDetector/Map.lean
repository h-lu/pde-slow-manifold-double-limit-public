module
public import Solution.BendTransfer.Pair
public import Solution.Rotation.Perturb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The terminal mean functional and its pullback to the full space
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

def labelPart (p : Data) (e : ℝ) : D →L[ℝ] W := clipCL (J p e) ∘L labelCL

theorem labelPart_apply (p : Data) (e : ℝ) (v : D) : labelPart p e v = unitLabel p e v := rfl

theorem labelPart_norm (p : Data) (e : ℝ) (v : D) : ‖labelPart p e v‖ ≤ ‖v‖ :=
  (norm_clip_le _ _).trans (WithLp.norm_snd_le _ _)

def readBend (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W)
    (d u : ℝ) (y : ℝ → X) : W →L[ℝ] ℝ :=
  (grain p e)⁻¹ • ((y u 0)⁻¹ • (aMeanCL ∘L colDiff p n e φ κ₀ c v d u))

theorem readBend_apply (v : W) :
    readBend p n e φ κ₀ c v₀ d u y v =
      (grain p e)⁻¹ * terminalRatio (bendFast p n e φ κ₀ c v₀ d v) y u := by
  rw [terminalRatio,div_eq_mul_inv,mul_comm _ (y u 0)⁻¹]
  rfl

def bendProbe (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W)
    (d u : ℝ) (y : ℝ → X) (P₁ : Col) : E →L[ℝ] ℝ :=
  leastSize P₁ • (readBend p n e φ κ₀ c v d u y ∘L labelPart p e ∘L dagger P₁)

theorem Split.bend_probe (h : Split P₁) (v : D) :
    bendProbe p n e φ κ₀ c v₀ d u y P₁ (P₁ v) =
      leastSize P₁ * readBend p n e φ κ₀ c v₀ d u y (labelPart p e v) := by
  change leastSize P₁ * readBend p n e φ κ₀ c v₀ d u y (labelPart p e (dagger P₁ (P₁ v))) = _
  rw [h.left]

end FoldManifolds
