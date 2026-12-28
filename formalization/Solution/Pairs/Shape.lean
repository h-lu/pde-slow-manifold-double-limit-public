module
public import Solution.Pairs.Hessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The small factor of the Hessian during the initial fast transient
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

def vvStart (p : Data) (A : ℝ → ℝ) (e τ : ℝ) (F₀ : Scalar) :=
  second F₀ (rowPoint p A e τ) eV eV

def formTrace (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (i j : ℕ)
    (F₀ : Scalar) (t : ℝ) :=
  waveForm F₀ (rowPoint p A e t) (waveRatio p n e τ A k i t) (waveRatio p n e τ A k j t)

def formCost (p : Data) (C D₀ : ℝ) :=
  (D₀*(waveTilt p C 1+1)*4*waveTilt p C 1+D₀*waveTilt p C 1)*μ p 1+D₀*(C+1)

def formShift (p : Data) (C D₀ : ℝ) :=
  D₀*(waveTilt p C 1+1)*64*waveTilt p C 1*μ p 1

def layerSize (p : Data) (A : ℝ → ℝ) (e τ : ℝ) (j : ℕ) (F₀ : Scalar) :=
  |vvStart p A e τ F₀| + layerTime p e j

theorem HighZone.layer_size (h : HighZone p C e j) (A : ℝ → ℝ) (τ : ℝ) (F₀ : Scalar) :
    0 < layerSize p A e τ j F₀ := add_pos_of_nonneg_of_pos (abs_nonneg _) h.layer

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem form_nn (hD : 0 ≤ D₀) : 0 ≤ formCost p C D₀ := by
  have := g.tilt Nat.one_pos
  have := μ_nonneg p 1
  have := g.cap.positive
  unfold formCost; positivity

theorem shift_nn (hD : 0 ≤ D₀) : 0 ≤ formShift p C D₀ := by
  have := g.tilt Nat.one_pos
  have := μ_nonneg p 1
  unfold formShift; positivity

variable (h : HighZone p C e j) (hf : ScalarBudget (l+4) b D₀ f₀)
include h hf

theorem form_base (hi : Neighbors i j) (hk : keeps n i) (hk' : keeps n j)
    (ht : t ∈ Icc τ T) :
    |formTrace p n e τ A k i j f₀ t-vvStart p A e τ f₀| *highFade p e j (t-τ) ≤
      formCost p C D₀ * layerTime p e j := by
  let x := rowPoint p A e t
  have hc := hf.1
  have hx := g.tilt Nat.one_pos
  have ht' := g.in_box ht
  have ha := g.ratio_cap hk' ht
  have hb := (g.ratio_bound hi.first hk ht).trans (g.fast_tilt hi)
  have hd := g.ratio_bound hi.second hk' ht
  rw [tilt_eq p C j] at hd
  have h₀ := (hf.form_base ht' ha (waveRatio p n e τ A k i t)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
      (mul_le_mul_of_nonneg_left hd hc))
  have h₁ := (hf.second_change ht' (g.in_box (left_mem_Icc.mpr g.endTime.1)) norm_eV norm_eV).trans
    (mul_le_mul_of_nonneg_left (g.point_motion ht) hc)
  have h₂ := (abs_sub_le (formTrace p n e τ A k i j f₀ t) (second f₀ x eV eV)
    (vvStart p A e τ f₀)).trans (add_le_add h₀ h₁)
  have hh := highFade_pos p e j (t-τ)
  refine (mul_le_mul_of_nonneg_right h₂ hh.le).trans ?_
  have hs := (mul_le_of_le_one_right (sq_nonneg (spacing j))
    (h.fade_le (sub_nonneg.mpr ht.1))).trans h.square
  have hC := g.cap.positive
  unfold formCost
  linarith only [mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ D₀*(waveTilt p C 1+1)*4*waveTilt p C 1+D₀*waveTilt p C 1),
    mul_le_mul_of_nonneg_left (h.moment (t-τ)) (by positivity : 0 ≤ D₀*(C+1))]

theorem form_neighbor (hi : Neighbors i j) (hk : keeps n i) (hk' : keeps n j)
    (ht : t ∈ Icc τ T) :
    |formTrace p n e τ A k i j f₀ t-formTrace p n e τ A k j j f₀ t| ≤
      formShift p C D₀ * spacing j * layerTime p e j := by
  have hc := hf.1
  have hx := g.tilt Nat.one_pos
  have hz := h.spacing_pos
  refine (hf.form_change (g.in_box ht) (g.ratio_cap hk' ht) _ _).trans
    ((mul_le_mul_of_nonneg_left (g.near_slope hi hk hk' ht) (by positivity)).trans ?_)
  unfold formShift
  linarith only [mul_le_mul_of_nonneg_left h.square
    (by positivity : 0 ≤ D₀*(waveTilt p C 1+1)*64*waveTilt p C 1*spacing j)]

theorem form_le (hi : Neighbors i j) (hk : keeps n i) (hk' : keeps n j)
    (ht : t ∈ Icc τ T) :
    |formTrace p n e τ A k i j f₀ t| *highFade p e j (t-τ) ≤
      (formCost p C D₀+1)*layerSize p A e τ j f₀ := by
  have h₀ := g.form_base h hf hi hk hk' ht
  have ha := abs_nonneg (vvStart p A e τ f₀)
  have hu := mul_le_of_le_one_right ha (h.fade_le (sub_nonneg.mpr ht.1))
  have hv := mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub
    (formTrace p n e τ A k i j f₀ t) (vvStart p A e τ f₀)) (highFade_pos p e j (t-τ)).le
  unfold layerSize
  linarith only [h₀,hu,hv,mul_nonneg (g.form_nn hf.1) ha,h.layer]

end WaveLaunch

end FoldManifolds

