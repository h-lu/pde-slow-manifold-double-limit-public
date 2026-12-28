module
public import Solution.Pairs.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform low frequency bounds for slopes and integrating factors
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

def normalCap (p : Data) (C : ℝ) := μ p 2 + waveDrag p C
def slopeCap (p : Data) (C : ℝ) := normalCap p C * (2*waveTilt p C 1+1)

theorem WaveCap.linear (h : WaveCap W₀ τ T C) (ht : t ∈ Icc τ T) (hr : |r| ≤ R) :
    |W₀.a t*r+W₀.b t| ≤ C*(R+1) ∧ |W₀.c t*r+W₀.d t| ≤ C*(R+1) := by
  obtain ⟨ha,hb,hc,hd⟩ := h.bound t ht
  have hi (x y : ℝ) (hx : |x| ≤ C) (hy : |y| ≤ C) : |x*r+y| ≤ C*(R+1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,mul_add,mul_one]
    exact add_le_add (mul_le_mul hx hr (abs_nonneg _) h.positive.le) hy
  exact ⟨hi _ _ ha hb,hi _ _ hc hd⟩

theorem WaveCap.normal_rate (h : WaveCap W₀ τ T C) (he : e ∈ Icc 0 1)
    (ht : t ∈ Icc τ T) (hr : |r| ≤ R) (hl : 0 ≤ L) :
    |W₀.normalRate e L t r| ≤ L+C*(R+1) := by
  obtain ⟨ha,_,hc,_⟩ := h.bound _ ht
  have hm : |r| *e ≤ R := (mul_le_of_le_one_right (abs_nonneg _) he.2).trans hr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg he.1]
  have hi := abs_add_le (-L) (W₀.a t)
  rw [abs_neg,abs_of_nonneg hl] at hi
  have hh := mul_le_mul hm hc (abs_nonneg _) ((abs_nonneg _).trans hr)
  linarith only [hh,hi,ha]

theorem WaveCap.riccati (h : WaveCap W₀ τ T C) (he : e ∈ Icc 0 1)
    (ht : t ∈ Icc τ T) (hr : |r| ≤ R) (hl : 0 ≤ L) :
    |W₀.riccati e L t r| ≤ (L+C*(R+1))*(2*R+1) := by
  obtain ⟨hf,hs⟩ := h.linear ht hr
  have hv := (abs_nonneg _).trans hr
  have hh := (abs_nonneg _).trans hs
  have hx : |W₀.fast L t r 1| ≤ L*R+C*(R+1) := by
    rw [WaveMatrix.fast,mul_one]
    refine (abs_add_le _ _).trans (add_le_add ?_ hf)
    rw [abs_mul,abs_neg,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hr hl
  have hy : |W₀.slow e L t r 1| ≤ L+C*(R+1) := by
    rw [WaveMatrix.slow,mul_one,mul_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg he.1,abs_of_nonneg hl]
    exact add_le_add (mul_le_of_le_one_left hl he.2)
      ((mul_le_of_le_one_left (abs_nonneg _) he.2).trans hs)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [hx,mul_le_mul hr hy (abs_nonneg _) hv,hl,mul_nonneg hh hv]

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem normal_pos : 0 < normalCap p C := add_pos_of_nonneg_of_pos (μ_nonneg _ _) g.drag

theorem slope_pos : 0 < slopeCap p C :=
  mul_pos g.normal_pos (by have := g.tilt Nat.one_pos; positivity)

theorem normal_bound (hk : keeps n m) (hm : m ≤ 2) (ht : t ∈ Icc τ T) :
    |((waveMatrix p A e).row m).normalRate e (μ p m) t (waveRatio p n e τ A k m t)| ≤
      normalCap p C :=
  ((g.cap.row m).normal_rate ⟨g.small.1.le,g.one⟩ ht (g.ratio_cap hk ht)
    (μ_nonneg p m)).trans (add_le_add_left (μ_mono _ hm) _)

theorem ratio_motion (hk : keeps n m) (hm : m ≤ 2) (ht : t ∈ Icc τ T) :
    |waveRatio p n e τ A k m t - entryLine p m| ≤ slopeCap p C * (t-τ) := by
  have hx := g.ratio_line hk
  rw [← g.ratio_start hk]
  rcases ht.1.eq_or_lt with h|h
  · simp [h]
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ h
    (hx.cont.mono (Icc_subset_Icc_right ht.2)) fun _ hs => hx.ode _ (Ioo_subset_Ioo_right ht.2 hs)
  rw [← div_le_iff₀ (sub_pos.mpr h),← abs_of_pos (sub_pos.mpr h),← abs_div,← he]
  have hi := Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht.2 hs)
  exact ((g.cap.row m).riccati ⟨g.small.1.le,g.one⟩ hi (g.ratio_cap hk hi)
    (μ_nonneg p m)).trans (mul_le_mul_of_nonneg_right (add_le_add_left (μ_mono _ hm) _)
      (by have := g.tilt Nat.one_pos; positivity))

end WaveLaunch

end FoldManifolds
