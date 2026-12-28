module
public import Solution.Swing.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A rank-independent cost for the signed displacement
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

def swingPrice (p : Data) (e : ℝ) :=
  144*bandFactor p e (3/100)*(e⁻¹)^4*(grain p e)⁻¹

theorem swingPrice_pos (p : Data) (he : 0 < e) : 0 < swingPrice p e := by
  have := bandFactor_pos p e (3/100)
  have := grain_pos p e
  unfold swingPrice
  positivity

theorem Moderate.swing (hh : 1/2 < p.h) (hB : 1 ≤ p.B) : Moderate p (swingPrice p) :=
  (((const hB 144).mul (steps hh hB (by norm_num))).mul
    ((reciprocal hB).pow 4)).mul (grain_inv hB)

theorem swingCap_formula (he : 0 < e) (p : Data) (u : ℝ) :
    swingCap p e u = 72*tiltWeight p e u*(e⁻¹)^4 := by
  have := tiltWeight_pos p e u
  unfold swingCap normalWidth
  field_simp
  ring

theorem swing_price (he : 0 < e) (hu : u ≤ last p e) :
    swingCap p e u*(grain p e)⁻¹*(2*Real.exp ((u-past p e)/100)) ≤ swingPrice p e := by
  have hg := grain_pos p e
  have hr := mul_le_mul_of_nonneg_right
    (bandFactor_bound (β := 3/100) (by norm_num) hu)
    (show 0 ≤ 144*(e⁻¹)^4*(grain p e)⁻¹ by positivity)
  rw [show 3/100*(u-past p e) = A₀*(u-past p e)+(u-past p e)/100 by unfold A₀; ring,
    Real.exp_add] at hr
  rw [swingCap_formula he,tiltWeight,swingPrice]
  linarith only [hr]

end FoldManifolds

