module
public import Solution.Pairs.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential moments on an interval of arbitrary length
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

def fade (D s : ℝ) := Real.exp (-D*s)

theorem fade_pos (D s : ℝ) : 0 < fade D s := Real.exp_pos _

theorem fade_le_one (hD : 0 ≤ D₀) (hs : 0 ≤ s) : fade D₀ s ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) hs)

theorem fade_cont (D₀ τ : ℝ) : Continuous (fun s => fade D₀ (s-τ)) := by
  unfold fade; fun_prop

theorem fade_pow (D₀ s : ℝ) (j : ℕ) : fade D₀ s^j = fade (j*D₀) s := by
  rw [fade,← Real.exp_nat_mul,fade]; congr 1; ring

theorem fade_anti (h : D₀ ≤ D₁) (hs : 0 ≤ s) : fade D₁ s ≤ fade D₀ s :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hs)

theorem fade_step (hd : 0 < D₀) (s : ℝ) : s*fade D₀ s ≤ D₀⁻¹ := by
  rw [fade,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),inv_mul_eq_div,
    le_div_iff₀ hd]
  linarith [Real.add_one_le_exp (D₀*s)]

theorem fade_diff (D₀ D₁ s : ℝ) :
    fade D₀ s-fade D₁ s ≤ (D₁-D₀)*s*fade D₀ s := by
  have hi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(D₁-D₀)*s)) (fade_pos D₀ s).le
  unfold fade at *
  rw [← Real.exp_add,show -(D₁-D₀)*s + -D₀*s = -D₁*s by ring] at hi
  linarith only [hi]

theorem fade_integral (hd : 0 < D₀) (τ T : ℝ) :
    (∫ t in τ..T, fade D₀ (t-τ)) = (1-fade D₀ (T-τ))/D₀ := by
  have hh (t : ℝ) : HasDerivAt (fun s => -fade D₀ (s-τ)/D₀) (fade D₀ (t-τ)) t := by
    unfold fade
    convert ((((hasDerivAt_id' t).sub_const τ).const_mul (-D₀)).exp.neg.div_const D₀) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    ((fade_cont D₀ τ).intervalIntegrable _ _),sub_self,show fade D₀ 0 = 1 by simp [fade]]
  ring

theorem fade_majorant (hd : 0 < D₀) (hm : 0 ≤ H) (ht : τ ≤ T)
    (hf : ∀ t ∈ Icc τ T, |φ t| ≤ H*fade D₀ (t-τ)) :
    |∫ t in τ..T, φ t| ≤ H*D₀⁻¹ := by
  rw [← Real.norm_eq_abs]
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := φ)
    (g := fun t => H*fade D₀ (t-τ)) ht
    (Eventually.of_forall fun t ht => (Real.norm_eq_abs _).trans_le (hf t (Ioc_subset_Icc_self ht)))
    ((continuous_const.mul (fade_cont _ _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,fade_integral hd] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ hm)
  rw [← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (fade_pos _ _).le) hd.le

def highFade (p : Data) (e : ℝ) (j : ℕ) (s : ℝ) := fade (fastRate p e j) s

namespace HighZone
variable (h : HighZone p C e j)
include h

theorem fade_le (hs : 0 ≤ s) : highFade p e j s ≤ 1 := fade_le_one h.pos.le hs
theorem moment (s : ℝ) : s*highFade p e j s ≤ layerTime p e j := fade_step h.pos s

theorem high_le (hi : Neighbors i j) (hd : 0 < waveDrag p C) (hs : 0 ≤ s) :
    attenuation e (μ p i-waveDrag p C) s ≤ highFade p e j s^3 := by
  rw [highFade,fade_pow]
  exact fade_anti (by push_cast; exact h.damping hi hd) hs

theorem main_le (hs : 0 ≤ s) : attenuation e (μ p j) s ≤ highFade p e j s^3 := by
  rw [highFade,fade_pow]
  exact fade_anti (by push_cast; unfold fastRate; linarith [mul_nonneg h.rate.1.le (μ_nonneg p j)]) hs

end HighZone

end FoldManifolds
