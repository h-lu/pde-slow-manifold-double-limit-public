module
public import Solution.Pairs.Signals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating factor for the transverse scalar equation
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

def reverseGrowth (φ : ℝ → ℝ) (τ t : ℝ) := Real.exp (-(∫ s in τ..t, φ s))

theorem reverseGrowth_pos (φ : ℝ → ℝ) (τ t : ℝ) : 0 < reverseGrowth φ τ t := Real.exp_pos _

@[simp] theorem reverseGrowth_start (φ : ℝ → ℝ) (τ : ℝ) : reverseGrowth φ τ τ = 1 := by
  simp [reverseGrowth]

theorem reverseGrowth_curve (h : ContinuousOn φ (Icc τ T)) (ht : τ ≤ T) :
    TimeCurve τ T (reverseGrowth φ τ) (fun t => -φ t*reverseGrowth φ τ t) := by
  obtain ⟨_,hc,hd⟩ := integral_primitive ht h 0
  simp only [zero_add] at hc hd
  refine ⟨hc.neg.rexp,h.neg.mul hc.neg.rexp,fun t hi => ?_⟩
  rw [mul_comm]
  exact (hd _ hi).neg.exp

theorem reverseGrowth_formula (h : ContinuousOn φ (Icc τ T)) (hf : ContinuousOn ψ (Icc τ T))
    (hc : ContinuousOn χ (Icc τ T))
    (hg : ∀ t ∈ Ioo τ T, HasDerivAt χ (φ t * χ t + ψ t) t)
    (ht : t ∈ Icc τ T) :
    reverseGrowth φ τ t * χ t =
      χ τ + ∫ s in τ..t, reverseGrowth φ τ s * ψ s := by
  have hw := reverseGrowth_curve h (ht.1.trans ht.2)
  have hu : TimeCurve τ T (fun s => reverseGrowth φ τ s*χ s)
      (fun s => reverseGrowth φ τ s*ψ s) := by
    refine ⟨hw.1.mul hc,hw.1.mul hf,fun s hs => ?_⟩
    convert (hw.3 s hs).mul (hg s hs) using 1
    ring
  rw [hu.ftc ht,reverseGrowth_start,one_mul,add_sub_cancel]

theorem exp_weighted_error (hz : 0 ≤ r) (hr : r ≤ 1) (hx : |a| ≤ b) (he : Real.exp a*r ≤ 1) :
    |Real.exp a-1| *r ≤ b := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha))]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    rw [abs_of_nonneg ha] at hx
    linarith only [hx,mul_le_mul_of_nonneg_right h hz,mul_le_mul_of_nonneg_left he ha]
  have hn := le_of_not_ge ha
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hn))]
  rw [abs_of_nonpos hn] at hx
  exact (mul_le_of_le_one_right (by linarith [Real.exp_le_one_iff.mpr hn]) hr).trans
    (by linarith only [hx,Real.add_one_le_exp a])

theorem bound_primitive (ht : t ∈ Icc τ T) (hh : ∀ s ∈ Icc τ T, |φ s| ≤ H) :
    |∫ s in τ..t, φ s| ≤ H*(t-τ) := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := H) ?_).trans ?_
  · intro s hs
    rw [uIoc_of_le ht.1] at hs
    exact (Real.norm_eq_abs _).le.trans (hh _ (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hs)))
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
theorem reverseGrowth_le (ht : t ∈ Icc τ T) (hh : ∀ s ∈ Icc τ T, |φ s| ≤ H) :
    reverseGrowth φ τ t ≤ Real.exp (H*(t-τ)) :=
  Real.exp_le_exp.mpr ((neg_le_abs _).trans (bound_primitive ht hh))

theorem reverseGrowth_error (hd : 0 < D₀) (hD : H ≤ D₀)
    (ht : t ∈ Icc τ T) (hh : ∀ s ∈ Icc τ T, |φ s| ≤ H) :
    |reverseGrowth φ τ t-1| *fade D₀ (t-τ) ≤ H*(t-τ) := by
  have hu := bound_primitive ht hh
  refine exp_weighted_error (fade_pos _ _).le (fade_le_one hd.le (sub_nonneg.mpr ht.1))
    (by rw [abs_neg]; exact hu) ?_
  rw [fade,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [(abs_le.mp hu).1,mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr ht.1)]

end FoldManifolds
