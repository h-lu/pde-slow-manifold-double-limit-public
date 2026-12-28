module
public import Solution.CenterCost.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform validity of all absorption inequalities before any choice of rank or label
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
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}

theorem center_costs (g : ForceJets p d₀ K b C M) (hB : 1 ≤ p.B)
    (hD : D ∈ Ioc 0 (Real.exp (-1))) (hR : 0 < R) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), CenterCosts p e (drive p D e) R η := by
  have h₀ := Moderate.steps g.order hB (by norm_num [A₀] : 0 ≤ A₀)
  have h₁ := Moderate.steps g.order hB (by norm_num : (0:ℝ) ≤ 1/100)
  have h₂ := (Moderate.reciprocal hB).pow 2
  have h₃ := (((Moderate.const hB 4).mul h₀).mul h₂).field_leak hB hD one_pos
  have h₄ := (h₀.mul (Moderate.const hB R)).leaks g hB hD (half_pos hη)
  have h₅ := ((((((Moderate.const hB 8).mul h₁).mul h₀).mul
    (Moderate.weight_power hB)).mul (Moderate.const hB R)).mul h₂).leaks g hB hD
      (half_pos (sq_pos_of_pos hR))
  have h₆ := (Moderate.const hB 1).field_leak hB hD one_pos
  filter_upwards [tiny_mul (3*p.b) (sq_pos_of_pos (half_pos hη)),h₁.leaks g hB hD one_pos,
    h₃,h₄,h₅,h₆,self_mem_nhdsWithin] with e he ha hb hc hd hf ht
  have hp : 0 < e := ht
  have hb₀ := bandFactor_pos p e A₀
  have hb₁ := bandFactor_pos p e (1/100)
  have hq := Real.rpow_pos_of_pos (q_pos p (J p e)) p.h
  rw [abs_of_pos hb₁] at ha
  rw [abs_of_pos (by positivity),inv_pow,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (sq_pos_of_pos hp)] at hb
  rw [abs_of_pos (by positivity)] at hc
  rw [abs_of_pos (by positivity),inv_pow,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (sq_pos_of_pos hp)] at hd
  rw [abs_one,mul_one] at hf
  exact ⟨he.le,by linarith only [hc],by linarith only [hb],by linarith only [ha],hf,
    by linarith only [hd,mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos hR)]⟩

end FoldManifolds

