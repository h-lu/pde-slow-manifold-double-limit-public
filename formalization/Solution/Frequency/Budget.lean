module
public import Solution.Frequency.Costs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All constants for the low-plane inversion under one subexponential bound
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}

variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}

namespace HighSequence
variable (h : HighSequence f₁ ε₁ ν)
include h

theorem budgets (g : ForceJets p l K b C M) (N D₀ H : ℝ)
    (hL : 0 < L) (hB : 0 < B) (hs : 0 < σ) :
    ∀ᶠ x in f₁, TurnBudget p l b C M N D₀ H L B (ε₁ x) (ν x) (sizeCap σ (ν x)) := by
  have ht := (h.scalar (Real.exp (4*p.b*(waveDrag p C+μ p 2)))).mul h.reciprocal
  have hm := (h.scalar (2*mixedCap p C D₀ H)).mul (h.exponential ((4*C+3)*(4*p.b)))
  have hn := (h.exponential (normalCap p C*(4*p.b))).mul (h.inverse_floor p L B)
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),(h.scalar 4).bound hs,
    (h.scalar (C+1)).bound hs,h.reciprocal.bound hs,
    (h.scalar (lineCap p C*Real.exp (4*p.b*waveDrag p C))).bound hs,
    ht.bound hs,hm.bound hs,hn.bound hs,(h.free g).bound hs,(h.change g N).bound hs,
    (h.speed_change g).bound hs,(h.column g N H).bound hs,(h.scalar (rootLip p+1)).bound hs]
    with x hj h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  refine ⟨h₀,h₁,h₂,h₃,?_,?_,?_,h₇,h₈,h₉,h₁₀,h₁₁⟩
  · rwa [div_eq_mul_inv]
  · rwa [← mul_div_assoc]
  have hi : 0 < testFloor p L B (ν x) := by
    have := waveWeight_pos p (ν x)
    have : 0 < (ν x:ℝ) := Nat.cast_pos.mpr hj
    unfold testFloor spacing
    positivity
  rw [← mul_div_assoc,← div_le_iff₀ hi,div_eq_mul_inv (Real.exp _)]
  exact h₆

theorem small (hs : 0 < σ) {m : ℕ} (hm : m < 64) :
    Tendsto (fun x => sizeCap σ (ν x)^m * smallTurn σ (ν x)) f₁ (𝓝 0) := by
  have hp : 0 < (64-m)*σ :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hm)) hs
  apply (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h.cast.const_mul_atTop hp))).congr
  intro x
  simp only [Function.comp_apply,sizeCap,smallTurn,← Real.exp_nat_mul,← Real.exp_add]
  congr 1; ring

theorem small_turn (hs : 0 < σ) : Tendsto (fun x => smallTurn σ (ν x)) f₁ (𝓝 0) := by
  simpa using h.small hs (by decide : 0 < 64)

theorem turn_loss (hs : 0 < σ) :
    Tendsto (fun x => turnLoss (sizeCap σ (ν x)) (smallTurn σ (ν x))) f₁ (𝓝 0) := by
  have hi := (h.small hs (by decide : 5 < 64)).const_mul 8
  rw [mul_zero] at hi
  exact hi.congr fun x => by unfold turnLoss; ring

end HighSequence

end FoldManifolds
