module
public import Solution.Pairs.Contract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common high frequency scale for the three low outputs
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

def spacing (j : ℕ) := (j:ℝ)⁻¹
def fastRate (p : Data) (e : ℝ) (j : ℕ) := e*μ p j/16
def layerTime (p : Data) (e : ℝ) (j : ℕ) := (fastRate p e j)⁻¹

structure Neighbors (i j : ℕ) : Prop where
  large : 4 ≤ j
  below : i ≤ j
  close : j ≤ i+2

namespace Neighbors
variable (h : Neighbors i j)
include h

theorem first : 0 < i := by have := h.large; have := h.close; omega
theorem second : 0 < j := h.first.trans_le h.below

theorem spacing_pos : 0 < spacing j :=
  inv_pos.mpr (Nat.cast_pos.mpr h.second)

theorem spacing_le : spacing j ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast h.second)

theorem beat_eq : beat i j = j-i := by unfold beat; rw [Nat.sub_eq_zero_of_le h.below,zero_add]
theorem beat_le : beat i j ≤ 2 := by rw [h.beat_eq]; have := h.close; omega

theorem lower (p : Data) : μ p j ≤ 4*μ p i := by
  have hj : (j:ℝ) ≤ 2*i := by exact_mod_cast (by have := h.close; have := h.large; omega : j ≤ 2*i)
  rw [μ_eq_mul_sq p j,μ_eq_mul_sq p i]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj 2) (μ_nonneg p 1)]

theorem upper (p : Data) : μ p j-μ p i ≤ 4*spacing j*μ p j := by
  have hj : (j:ℝ) ≤ i+2 := by exact_mod_cast h.close
  have hi : (i:ℝ) ≤ j := by exact_mod_cast h.below
  have hm : (j:ℝ)^2-(i:ℝ)^2 ≤ 4*j := by
    nlinarith only [mul_le_mul_of_nonneg_right (show (j:ℝ)-i ≤ 2 by linarith) (show
      0 ≤ (j:ℝ)+i by positivity),hi]
  have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr h.second
  rw [μ_eq_mul_sq p j,μ_eq_mul_sq p i,spacing,
    show 4*(j:ℝ)⁻¹ * ((j:ℝ)^2*μ p 1) = 4*j*μ p 1 by field_simp,← sub_mul]
  exact mul_le_mul_of_nonneg_right hm (μ_nonneg _ _)

end Neighbors

theorem tilt_eq (p : Data) (C : ℝ) (j : ℕ) :
    waveTilt p C j = waveTilt p C 1*spacing j^2 := by
  unfold waveTilt spacing
  rw [μ_eq_mul_sq p j,div_eq_mul_inv,div_eq_mul_inv,inv_pow,mul_inv]
  ring

theorem WaveLaunch.fast_tilt (g : WaveLaunch p n l K b C M e τ T δ A k)
    (h : Neighbors i j) : waveTilt p C i ≤ 4*waveTilt p C 1*spacing j^2 := by
  rw [mul_assoc,← tilt_eq, waveTilt,waveTilt,← mul_div_assoc,div_le_div_iff₀
    (μ_pos p g.length h.first) (μ_pos p g.length h.second)]
  linarith only [mul_le_mul_of_nonneg_left (h.lower p) g.width.le]

theorem WaveLaunch.near_slope (g : WaveLaunch p n l K b C M e τ T δ A k)
    (h : Neighbors i j) (hk : keeps n i) (hk' : keeps n j) (ht : t ∈ Icc τ T) :
    |waveRatio p n e τ A k i t-waveRatio p n e τ A k j t| ≤
      64*waveTilt p C 1*spacing j^2*spacing j := by
  have hu := (h.upper p).trans (mul_le_mul_of_nonneg_left
    (h.lower p) (mul_nonneg (by norm_num) h.spacing_pos.le))
  refine (g.ratio_diff h.first h.below hk hk' ht).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (μ_pos p g.length h.first),tilt_eq p C j]
  linarith only [mul_le_mul_of_nonneg_right hu
    (mul_nonneg (g.tilt Nat.one_pos).le (sq_nonneg (spacing j)))]

structure HighZone (p : Data) (C e : ℝ) (j : ℕ) : Prop where
  length : 0 < p.L
  rate : e ∈ Ioc 0 1
  large : 4 ≤ j
  scale : normalCap p C ≤ fastRate p e j
  unit : 1 ≤ fastRate p e j

namespace HighZone
variable (h : HighZone p C e j)
include h

theorem self : Neighbors j j := ⟨h.large,le_rfl,by omega⟩
theorem spacing_pos : 0 < spacing j := h.self.spacing_pos
theorem spacing_le : spacing j ≤ 1 := h.self.spacing_le
theorem pos : 0 < fastRate p e j := zero_lt_one.trans_le h.unit
theorem layer : 0 < layerTime p e j := inv_pos.mpr h.pos
theorem layer_le : layerTime p e j ≤ 1 := inv_le_one_of_one_le₀ h.unit
theorem exact_scale : fastRate p e j*layerTime p e j = 1 := mul_inv_cancel₀ h.pos.ne'

theorem rescale : e*μ p 1*layerTime p e j = 16*spacing j^2 := by
  have hj : 0 < (j:ℝ) := Nat.cast_pos.mpr h.self.second
  have hl := μ_pos p h.length Nat.one_pos
  have he := h.rate.1
  unfold layerTime fastRate spacing
  rw [μ_eq_mul_sq p j]
  field_simp

theorem square : spacing j^2 ≤ μ p 1*layerTime p e j := by
  have hm := mul_le_of_le_one_left (mul_nonneg (μ_nonneg p 1) h.layer.le) h.rate.2
  linarith only [hm,h.rescale,sq_nonneg (spacing j)]

theorem damping (hi : Neighbors i j) (hd : 0 < waveDrag p C) :
    3*fastRate p e j ≤ e*(μ p i-waveDrag p C) := by
  have hx := h.scale
  unfold normalCap at hx
  unfold fastRate at *
  linarith only [hx,μ_nonneg p 2,mul_le_mul_of_nonneg_left (hi.lower p) h.rate.1.le,
    mul_le_of_le_one_left hd.le h.rate.2]

end HighZone

end FoldManifolds

