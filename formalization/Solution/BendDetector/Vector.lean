module
public import Solution.BendDetector.Functional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing the terminal fast vector with mean one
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

def principalTip (y : ℝ → X) (u : ℝ) := pt ((y u 0)⁻¹ • y u) 0

theorem Principal.tip (h : Principal p n l u V y) :
    aMean (principalTip y u) = 1 ∧ ‖principalTip y u‖ ≤ 2 := by
  rw [principalTip,pt_fast_norm,aMean,pt_fst,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    inv_mul_cancel₀ h.nonzero]
  exact ⟨rfl,h.output⟩

def swingCap (p : Data) (e u : ℝ) := 4/(e*normalWidth p e u)

theorem swingCap_ge (he : e ∈ Ioc 0 1) (ht : past p e ≤ u) : 1 ≤ swingCap p e u := by
  have h := normalWidth_range he ht
  rw [swingCap,one_le_div (mul_pos he.1 h.1)]
  exact (mul_le_of_le_one_right he.1.le h.2).trans (by linarith [he.2])

theorem swingCap_eq (he : e ∈ Ioc 0 1) (ht : past p e ≤ u) :
    e*(1/2)*(normalWidth p e u*swingCap p e u) = 2 := by
  have hm := (normalWidth_range he ht).1
  have h := he.1
  unfold swingCap
  field_simp
  ring

end FoldManifolds
