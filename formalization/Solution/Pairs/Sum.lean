module
public import Solution.Pairs.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform decay of the sum frequency and a bound for the difference frequency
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

namespace WavePair
variable (g : WavePair p n l K b C M e τ T δ N D₀ H A k i j Y)
include g

variable (h : HighZone p C e j) (hi : Neighbors i j)
include h hi

theorem force_weighted (m : ℕ) (hf : ScalarBudget (l+4) b D₀ f₀) (ht : t ∈ Icc τ T) :
    |pairWeight p i j m * waveSource p n e τ A k i j f₀ t| ≤
      mixedCap p C D₀ H * highFade p e j (t-τ) := by
  have hv : |vvStart p A e τ f₀| ≤ D₀ :=
    hf.second_entry (g.in_box (left_mem_Icc.mpr g.endTime.1)) norm_eV norm_eV
  have hx := g.form_nn hf.1
  have hh := highFade_pos p e j (t-τ)
  have hl : layerSize p A e τ j f₀ ≤ D₀+1 := add_le_add hv h.layer_le
  rw [abs_mul]
  refine (mul_le_mul (pairWeight_bound g.order g.length i j m) (g.source_le h hf hi g.left g.right ht)
    (abs_nonneg _) (productScale_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (add_nonneg hx zero_le_one)) (productScale_nonneg _)).trans (le_add_of_nonneg_left g.seed_cap))
    ((pow_le_pow_of_le_one hh.le (h.fade_le (sub_nonneg.mpr ht.1)) (by decide : 1 ≤ 5)).trans_eq
      (pow_one _)) (by positivity) g.mixed_nn

theorem energy_rate (hR : 4*C+3-2*e*μ p m ≤ 2*R) (hr : -fastRate p e j ≤ R)
    (ht : t ∈ Icc τ T) :
    |(Y t).fst m| + |(Y t).snd m| ≤ 2*mixedCap p C D₀ H * Real.exp (R*(t-τ)) := by
  by_cases hk : keeps n m
  · have hi' (f : Scalar) (hf : ScalarBudget (l+4) b D₀ f) (s : ℝ) (hs : s ∈ Icc τ T) :=
      (g.force_weighted h hi m hf hs).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hs.1))) g.mixed_nn)
    refine (g.forced hk).barrier (g.cap.row m) ⟨g.small.1.le,g.one⟩ (μ_nonneg _ _) hR
      (g.fast_start m) (g.seed_slow _) (hi' _ g.cubic.budget4.scalar.1) (fun s hs => ?_) ht
    have he : |slowFactor e m| ≤ 1 := by
      unfold slowFactor
      split
      · simp
      rw [abs_of_pos g.small.1]; exact g.one
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hi' _ g.cubic.budget4.scalar.2 s hs)
  rw [(g.missing hk ht).1,(g.missing hk ht).2,abs_zero,zero_add]
  have := g.mixed_nn
  positivity

theorem sum_decay (ht : t ∈ Icc τ T) :
    ‖Y t-pickRow (beat i j) (Y t)‖ ≤ 2*mixedCap p C D₀ H * highFade p e j (t-τ) := by
  rw [sub_eq_of_eq_add' (g.decomposition ht)]
  refine (singlePair_bound _ _ _).trans (g.energy_rate h hi ?_ (le_refl _) ht)
  have hu := g.cap.positive
  have hb := h.scale
  have hl : C ≤ waveDrag p C := le_mul_of_one_le_right hu.le g.line_one
  have hn := mul_le_mul_of_nonneg_left (μ_mono p (Nat.le_add_left j i)) h.rate.1.le
  have hf := h.unit
  unfold normalCap at hb
  unfold fastRate at *
  linarith only [hb,hl,hn,hf,μ_nonneg p 2]

theorem low_bound (m : ℕ) (ht : t ∈ Icc τ T) :
    |(Y t).fst m| + |(Y t).snd m| ≤
      2*mixedCap p C D₀ H * Real.exp ((4*C+3)*(t-τ)) :=
  g.energy_rate h hi (by linarith only [g.cap.positive,mul_nonneg h.rate.1.le (μ_nonneg p m)])
    (by linarith only [g.cap.positive,h.pos]) ht

end WavePair

end FoldManifolds

