module
public import Solution.Frequency.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A label scale strictly between the two last attenuations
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

def turnSize (p : Data) (e τ u : ℝ) (j : ℕ) :=
  Real.exp (-(e*(u-τ)*μ p 1)*j*((j:ℝ)-1))

structure TurnAge (p : Data) (e τ u σ : ℝ) (j : ℕ) : Prop where
  positive : 0 < σ
  age : 1024*σ ≤ e*(u-τ)*μ p 1
  large : 4 ≤ j
  margin : 1 ≤ σ*j

theorem turnSize_pos (p : Data) (e τ u : ℝ) (j : ℕ) : 0 < turnSize p e τ u j := Real.exp_pos _

namespace TurnAge
variable (h : TurnAge p e τ u σ j)
include h

theorem rank : 4 ≤ (j:ℝ) := by exact_mod_cast h.large

theorem separation : 1024*(σ*j) ≤ e*(u-τ)*μ p 1*j := by
  linarith only [mul_le_mul_of_nonneg_right h.age (Nat.cast_nonneg j (α := ℝ))]

theorem faster : e*(u-τ)*μ p 1*j ≤ e*(u-τ)*μ p j/4 := by
  rw [μ_eq_mul_sq p j]
  linarith only [mul_le_mul_of_nonneg_left h.rank
    ((by linarith only [h.margin] : 0 ≤ 1024*(σ*j)).trans h.separation)]

theorem long (hh : HighZone p C e j) : layerTime p e j ≤ u-τ := by
  apply (mul_le_mul_iff_right₀ hh.pos).mp
  rw [hh.exact_scale,fastRate]
  linarith only [h.faster,h.margin,h.separation]

theorem decay : turnSize p e τ u j ≤ Real.exp (-(128*σ)*(j:ℝ)^2) := by
  apply Real.exp_le_exp.mpr
  have hx : 0 ≤ e*(u-τ)*μ p 1*j := by linarith only [h.separation,h.margin]
  linarith only [mul_le_mul_of_nonneg_right h.separation (Nat.cast_nonneg j (α := ℝ)),
    hx,mul_le_mul_of_nonneg_left h.rank hx]

theorem small : turnSize p e τ u j ≤ smallTurn σ j := by
  refine h.decay.trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left h.rank
    (by linarith only [h.margin] : 0 ≤ σ*j),h.margin]

theorem hidden (ht : |e*μ p j*(t-u)| ≤ 1) :
    attenuation e (μ p j) (t-τ) ≤ smallTurn σ j*turnSize p e τ u j := by
  rw [smallTurn,turnSize,attenuation,← Real.exp_add,Real.exp_le_exp,μ_eq_mul_sq p j]
  rw [μ_eq_mul_sq p j] at ht
  linarith only [h.separation,h.margin,(abs_le.mp ht).1]

theorem high (ht : |e*μ p j*(t-u)| ≤ 1) : highFade p e j (t-τ) ≤ smallTurn σ j := by
  rw [highFade,fade,fastRate,smallTurn,Real.exp_le_exp]
  linarith only [h.faster,h.separation,h.margin,(abs_le.mp ht).1]

theorem visible (he : 0 < e) (ht : |e*μ p j*(t-u)| ≤ 1) :
    turnSize p e τ u j ≤ smallTurn σ j*attenuation e (μ p (j-1)) (t-τ) := by
  have hm : |e*μ p (j-1)*(t-u)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg he.le (μ_nonneg _ _))] at ht ⊢
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (μ_mono _ (Nat.sub_le _ _)) he.le) (abs_nonneg _)).trans ht
  rw [μ_eq_mul_sq p (j-1),Nat.cast_sub (by have := h.large; omega),Nat.cast_one] at hm
  rw [smallTurn,turnSize,attenuation,← Real.exp_add,Real.exp_le_exp,μ_eq_mul_sq p (j-1),
    Nat.cast_sub (by have := h.large; omega),Nat.cast_one]
  have hx : 0 ≤ e*(u-τ)*μ p 1 := by linarith only [h.age,h.positive]
  linarith only [h.separation,h.margin,(abs_le.mp hm).2,mul_le_mul_of_nonneg_left h.rank hx]

end TurnAge

end FoldManifolds
