module
public import Solution.Pairs.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform replacement of two neighboring slow amplitudes by one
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

theorem highFade_pos (p : Data) (e : ℝ) (j : ℕ) (s : ℝ) : 0 < highFade p e j s :=
  fade_pos _ _

theorem WaveLine.amplitude (g : WaveLine W₀ e L τ T C R H φ ψ)
    (ht : t ∈ Icc τ T) (hL : L ≤ B) :
    |ψ t-attenuation e B (t-τ)| ≤
      e*(B-L+H)*(t-τ)*attenuation e (L-H) (t-τ) := by
  have hh := sub_nonneg.mpr ht.1
  have hu : fade (e*B) (t-τ) ≤ attenuation e (L-H) (t-τ) :=
    fade_anti (mul_le_mul_of_nonneg_left (by linarith [g.height]) g.rate.le) hh
  rw [abs_le,neg_le_sub_iff_le_add,← sub_le_iff_le_add',sub_le_iff_le_add]
  constructor
  · have h₁ := fade_diff (e*B) (e*(L+H)) (t-τ)
    have h₂ := mul_le_mul_of_nonneg_right (show e*(L+H)-e*B ≤ e*(B-L+H) by
      linarith only [mul_le_mul_of_nonneg_left hL g.rate.le])
      (mul_nonneg hh (fade_pos (e*B) (t-τ)).le)
    have h₃ := mul_le_mul_of_nonneg_left hu
      (mul_nonneg (mul_nonneg g.rate.le (by linarith [g.height] : 0 ≤ B-L+H)) hh)
    change fade (e*B) (t-τ) ≤ _
    have hv : fade (e*(L+H)) (t-τ) ≤ ψ t := g.lower ht
    linarith only [h₁,h₂,h₃,hv]
  · have h₁ := fade_diff (e*(L-H)) (e*B) (t-τ)
    have hv : ψ t ≤ fade (e*(L-H)) (t-τ) := g.upper ht
    unfold attenuation fade at *
    linarith only [h₁,hv]

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k) (h : HighZone p C e j)
include g h

theorem slow_le (hi : Neighbors i j) (hk : keeps n i) (ht : t ∈ Icc τ T) :
    |waveSlow p n e τ A k i t| ≤ highFade p e j (t-τ)^3 := by
  have hl := g.harmonic hi.first hk
  rw [abs_of_pos (hl.pos ht)]
  exact (hl.upper ht).trans (h.high_le hi g.drag (sub_nonneg.mpr ht.1))

theorem slow_base (hi : Neighbors i j) (hk : keeps n i) (ht : t ∈ Icc τ T) :
    |waveSlow p n e τ A k i t-attenuation e (μ p j) (t-τ)| ≤
      (e*(μ p j-μ p i+waveDrag p C)*layerTime p e j)*highFade p e j (t-τ)^2 := by
  have hh := sub_nonneg.mpr ht.1
  have h₁ := (g.harmonic hi.first hk).amplitude ht (μ_mono p hi.below)
  have hx : 0 ≤ e*(μ p j-μ p i+waveDrag p C) :=
    mul_nonneg h.rate.1.le (add_nonneg (sub_nonneg.mpr (μ_mono _ hi.below)) g.drag.le)
  refine h₁.trans ((mul_le_mul_of_nonneg_left (h.high_le hi g.drag hh) (mul_nonneg hx hh)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (h.moment (t-τ))
    (mul_nonneg hx (sq_nonneg (highFade p e j (t-τ))))]

theorem slow_error (hk : keeps n j) (ht : t ∈ Icc τ T) :
    |waveSlow p n e τ A k j t-attenuation e (μ p j) (t-τ)| ≤
      waveDrag p C*layerTime p e j*highFade p e j (t-τ)^2 := by
  have hh := g.slow_base h h.self hk ht
  rw [sub_self,zero_add] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left g.drag.le h.rate.2) h.layer.le)
    (sq_nonneg _))

theorem slow_change (hi : Neighbors i j) (hk : keeps n i) (hk' : keeps n j)
    (ht : t ∈ Icc τ T) :
    |waveSlow p n e τ A k i t-waveSlow p n e τ A k j t| ≤
      (64+32*waveDrag p C/μ p 1)*spacing j*highFade p e j (t-τ)^2 := by
  have h₀ := g.slow_base h hi hk ht
  have h₁ := g.slow_base h h.self hk' ht
  have hu := μ_pos p g.length Nat.one_pos
  have hl : e*μ p j*layerTime p e j = 16 := by
    have hz := h.exact_scale
    unfold fastRate at hz
    linarith
  have hv := mul_le_mul_of_nonneg_right (hi.upper p) (mul_nonneg g.small.1.le h.layer.le)
  have hw : spacing j^2 ≤ spacing j := by nlinarith only [hi.spacing_pos,hi.spacing_le]
  have hm : e*(μ p j-μ p i+waveDrag p C)*layerTime p e j+
      e*(μ p j-μ p j+waveDrag p C)*layerTime p e j ≤
      (64+32*waveDrag p C/μ p 1)*spacing j := by
    rw [add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_right hv hu.le,
      congrArg (· * (spacing j*μ p 1)) hl,congrArg (· * waveDrag p C) h.rescale,
      mul_le_mul_of_nonneg_right hw g.drag.le]
  refine (abs_sub_le _ (attenuation e (μ p j) (t-τ)) _).trans ?_
  rw [abs_sub_comm (attenuation _ _ _)]
  exact (add_le_add h₀ h₁).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hm (sq_nonneg _))

end WaveLaunch

end FoldManifolds
