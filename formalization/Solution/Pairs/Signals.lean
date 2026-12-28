module
public import Solution.Pairs.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for the high input pair before low frequency transport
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

def slowShift (p : Data) (C : ℝ) := 64+32*waveDrag p C/μ p 1
def sourceShift (p : Data) (C D₀ : ℝ) :=
  formShift p C D₀+(formCost p C D₀+1)*slowShift p C
def diagonalCost (p : Data) (C D₀ : ℝ) := formCost p C D₀ + 2*D₀*waveDrag p C

theorem scalar_product_diff (a b c d : ℝ) :
    |a*b-c*d| ≤ |a-c| *|b| + |c| *|b-d| := by
  rw [← abs_mul,← abs_mul]
  exact (show a*b-c*d = (a-c)*b+c*(b-d) by ring) ▸ abs_add_le _ _

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem slowShift_pos : 0 < slowShift p C := by
  have := g.drag
  have := μ_pos p g.length Nat.one_pos
  unfold slowShift; positivity

theorem sourceShift_nn (hd : 0 ≤ D₀) : 0 ≤ sourceShift p C D₀ :=
  add_nonneg (g.shift_nn hd) (mul_nonneg (add_nonneg (g.form_nn hd) zero_le_one) g.slowShift_pos.le)

theorem diagonalCost_nn (hd : 0 ≤ D₀) : 0 ≤ diagonalCost p C D₀ :=
  add_nonneg (g.form_nn hd) (mul_nonneg (by positivity) g.drag.le)

variable (h : HighZone p C e j) (hf : ScalarBudget (l+4) b D₀ f₀)
include h hf

theorem source_le (hi : Neighbors i j) (hk : keeps n i) (hk' : keeps n j)
    (ht : t ∈ Icc τ T) :
    |waveSource p n e τ A k i j f₀ t| ≤
      (formCost p C D₀+1)*layerSize p A e τ j f₀ * highFade p e j (t-τ)^5 := by
  rw [g.source_eq hf hi.first hi.second hk hk' ht,abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (g.slow_le h hi hk ht)
    (g.slow_le h h.self hk' ht) (abs_nonneg _) (by have := highFade_pos p e j (t-τ); positivity))
    (abs_nonneg _)).trans ?_
  have hh := highFade_pos p e j (t-τ)
  exact (le_of_eq (by unfold formTrace; ring)).trans
    (mul_le_mul_of_nonneg_right (g.form_le h hf hi hk hk' ht)
      (show 0 ≤ highFade p e j (t-τ)^5 by positivity))

theorem source_neighbor (hi : Neighbors i j) (hk : keeps n i) (hk' : keeps n j)
    (ht : t ∈ Icc τ T) :
    |waveSource p n e τ A k i j f₀ t-waveSource p n e τ A k j j f₀ t| ≤
      sourceShift p C D₀*spacing j*layerSize p A e τ j f₀*highFade p e j (t-τ)^4 := by
  let Z := waveSlow p n e τ A k j t
  let U := waveSlow p n e τ A k i t
  let f := formTrace p n e τ A k i j f₀ t
  let f' := formTrace p n e τ A k j j f₀ t
  let E := highFade p e j (t-τ)
  let d := layerSize p A e τ j f₀
  have he : 0 < E := highFade_pos _ _ _ _
  have he' : E ≤ 1 := h.fade_le (sub_nonneg.mpr ht.1)
  have hd : layerTime p e j ≤ d := le_add_of_nonneg_left (abs_nonneg _)
  have hf' : |f'| *E ≤ (formCost p C D₀+1)*d := g.form_le h hf h.self hk' hk' ht
  have hx : |U| ≤ E^3 := g.slow_le h hi hk ht
  have hy : |Z| ≤ E^3 := g.slow_le h h.self hk' ht
  have h₀ : |f-f'| ≤ formShift p C D₀*spacing j*d :=
    (g.form_neighbor h hf hi hk hk' ht).trans
      (mul_le_mul_of_nonneg_left hd (mul_nonneg (g.shift_nn hf.1) h.spacing_pos.le))
  have h₁ : |U-Z| ≤ slowShift p C*spacing j*E^2 := g.slow_change h hi hk hk' ht
  rw [g.source_eq hf hi.first hi.second hk hk' ht,
    g.source_eq hf hi.second hi.second hk' hk' ht]
  refine (scalar_product_diff f (U*Z) f' (Z*Z)).trans ?_
  rw [abs_mul,← sub_mul,abs_mul]
  unfold sourceShift
  change _ ≤ _*spacing j*d*E^4
  have hb := mul_le_mul h₀ (mul_le_mul hx hy (abs_nonneg _) (by positivity))
    (by positivity) ((abs_nonneg _).trans h₀)
  have hc := mul_le_mul_of_nonneg_left (mul_le_mul h₁ hy (abs_nonneg _)
    ((abs_nonneg _).trans h₁)) (abs_nonneg f')
  have hi₀ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le he' (by decide : 4 ≤ 6))
    ((abs_nonneg _).trans h₀)
  have hs := mul_le_mul_of_nonneg_right hf'
    (mul_nonneg (mul_nonneg g.slowShift_pos.le h.spacing_pos.le)
      (by positivity : 0 ≤ E^4))
  linarith only [hb,hc,hi₀,hs]

theorem source_diagonal (hk : keeps n j) (ht : t ∈ Icc τ T) :
    |waveSource p n e τ A k j j f₀ t-vvStart p A e τ f₀*attenuation e (μ p j) (t-τ)^2| ≤
      diagonalCost p C D₀*layerTime p e j*highFade p e j (t-τ)^5 := by
  let f := formTrace p n e τ A k j j f₀ t
  let v := vvStart p A e τ f₀
  let E := highFade p e j (t-τ)
  let Z := waveSlow p n e τ A k j t
  let W := attenuation e (μ p j) (t-τ)
  have he : 0 < E := highFade_pos _ _ _ _
  have hh : |f-v| *E ≤ formCost p C D₀*layerTime p e j := g.form_base h hf h.self hk hk ht
  have hz : |Z| ≤ E^3 := g.slow_le h h.self hk ht
  have hv : |v| ≤ D₀ := hf.second_entry (g.in_box (left_mem_Icc.mpr g.endTime.1)) norm_eV norm_eV
  have hw : |W| ≤ E^3 :=
    (abs_of_pos (attenuation_pos _ _ _)).le.trans (h.main_le (sub_nonneg.mpr ht.1))
  have hw' : |Z-W| ≤ waveDrag p C*layerTime p e j*E^2 := g.slow_error h hk ht
  rw [g.source_eq hf h.self.second h.self.second hk hk ht,← sq]
  refine (scalar_product_diff f (Z^2) v (W^2)).trans ?_
  rw [abs_pow,sq_sub_sq,abs_mul]
  have hx := (abs_add_le Z W).trans (add_le_add hz hw)
  have hb := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz 2)
    (abs_nonneg (f-v)))
  have hc := mul_le_mul hv (mul_le_mul hx hw' (abs_nonneg _) ((abs_nonneg _).trans hx))
    (by positivity) hf.1
  change _ ≤ diagonalCost p C D₀ * layerTime p e j * E^5
  unfold diagonalCost
  linarith only [hb,hc,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ E^5)]

end WaveLaunch

end FoldManifolds
