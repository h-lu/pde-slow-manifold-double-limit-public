module
public import Solution.SmallVector.Label
public import Solution.PacketBand.Return
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The negative-order weight of a unit vector at the top retained frequency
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


def grain (p : Data) (e : ℝ) := (q p (J p e))^(-p.h)
def bulkRate (p : Data) (e : ℝ) := e*FoldManifolds.M p e/4
def bulkSize (p : Data) := 2*(1+(16:ℝ)^p.h)

theorem grain_pos (p : Data) (e : ℝ) : 0 < grain p e :=
  Real.rpow_pos_of_pos (q_pos _ _) _

theorem grain_inv (p : Data) (e : ℝ) : (grain p e)⁻¹ = (q p (J p e))^p.h := by
  rw [grain,Real.rpow_neg (q_pos _ _).le,inv_inv]

theorem grain_le (hh : 0 ≤ p.h) (e : ℝ) : grain p e ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (μ_nonneg _ _)) (neg_nonpos.mpr hh)

theorem bulkSize_ge (p : Data) : 2 ≤ bulkSize p := by
  unfold bulkSize
  linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 16) p.h]

theorem Moderate.grain_inv (hB : 1 ≤ p.B) : Moderate p (fun e => (grain p e)⁻¹) :=
  (Moderate.weight_power hB).by_eq fun e => (FoldManifolds.grain_inv p e).symm

theorem Moderate.unit_price {ψ : ℝ → ℝ} (hB : 1 ≤ p.B) (hψ : Moderate p ψ) :
    Moderate p (fun e => unitPrice e (ψ e)) :=
  ((const hB 12).mul (hψ.plus (const hB 2) hB)).mul (reciprocal hB)

end FoldManifolds

