module
public import Solution.Pairs.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the layer mass from the two common integrals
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

theorem HighZone.integral_floor (h : HighZone p C e j) (ht : layerTime p e j ≤ t-τ) :
    layerTime p e j/64 ≤ ∫ s in τ..t, fade (32*fastRate p e j) (s-τ) := by
  have hd := h.pos
  have hi : 1 ≤ fastRate p e j*(t-τ) :=
    h.exact_scale.symm.trans_le (mul_le_mul_of_nonneg_left ht hd.le)
  have hx : fade (32*fastRate p e j) (t-τ) ≤ 1/2 := by
    rw [fade,neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hi,Real.add_one_le_exp (32*fastRate p e j*(t-τ))])
  rw [fade_integral (by positivity),layerTime,← one_div]
  field_simp
  rw [mul_comm (fastRate p e j) 32]
  linarith only [hx]

theorem HighZone.square_att (h : HighZone p C e j) (s : ℝ) :
    attenuation e (μ p j) s^2 = fade (32*fastRate p e j) s := by
  have := h.pos
  rw [attenuation,← Real.exp_nat_mul,fade,fastRate]; congr 1; push_cast; ring

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

variable (h : HighZone p C e j) (hk : keeps n j) (ht : t ∈ Icc τ T)
include h hk ht

theorem diagonal_error (hf : ScalarBudget (l+4) b D₀ f₀) :
    |diagonalIntegral p n e τ A k j f₀ t -
      vvStart p A e τ f₀*(∫ s in τ..t, fade (32*fastRate p e j) (s-τ))| ≤
      diagonalCost p C D₀ * layerTime p e j^2 := by
  have hc := g.source_cont h.self.second h.self.second hk hk hf
  have hd := g.diagonalCost_nn hf.1
  have hl := h.layer
  rw [diagonalIntegral,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (((fade_cont _ _).const_mul _).intervalIntegrable _ _),sq,← mul_assoc]
  refine fade_majorant h.pos (mul_nonneg hd hl.le) ht.1 fun s hs => ?_
  change |waveSource p n e τ A k j j f₀ s - vvStart p A e τ f₀ * fade _ (s-τ)| ≤ _
  rw [← h.square_att]
  refine (g.source_diagonal h hf hk (Icc_subset_Icc_right ht.2 hs)).trans ?_
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (highFade_pos _ _ _ _).le
    (h.fade_le (sub_nonneg.mpr hs.1)) (by decide : 1 ≤ 5)).trans_eq (pow_one _))
    (mul_nonneg hd hl.le)

theorem diagonal_size (hf : ScalarBudget (l+4) b D₀ f₀) (hu : layerTime p e j ≤ t-τ) :
    layerSize p A e τ j f₀ * layerTime p e j ≤
      64*|diagonalIntegral p n e τ A k j f₀ t| +
        (64*diagonalCost p C D₀+1)*layerTime p e j^2 := by
  let v := vvStart p A e τ f₀
  let F := diagonalIntegral p n e τ A k j f₀ t
  let I := ∫ s in τ..t, fade (32*fastRate p e j) (s-τ)
  have hx : layerTime p e j /64 ≤ I := h.integral_floor hu
  have hf' : |F-v*I| ≤ diagonalCost p C D₀ * layerTime p e j^2 :=
    g.diagonal_error h hk ht hf
  have hb := abs_sub F (F-v*I)
  rw [sub_sub_cancel,abs_mul,abs_of_nonneg ((div_nonneg h.layer.le (by norm_num : (0:ℝ) ≤ 64)).trans hx)] at hb
  change (|v|+layerTime p e j)*_ ≤ 64*|F|+_
  linarith only [hb,hf',mul_le_mul_of_nonneg_left hx (abs_nonneg v)]

theorem mass_estimate (c₀ : CubicForces p l K b C M D₀ H) (hu : layerTime p e j ≤ t-τ) :
    e*(layerMass p A e τ j*layerTime p e j) ≤
      64*(|diagonalIntegral p n e τ A k j p.R.f t| +
          |e*diagonalIntegral p n e τ A k j p.R.g t|) +
        (128*diagonalCost p C D₀+2)*layerTime p e j^2 := by
  have hf := g.diagonal_size h hk ht c₀.budget4.scalar.1 hu
  have hg := g.diagonal_size h hk ht c₀.budget4.scalar.2 hu
  have ha := mul_le_of_le_one_left (mul_nonneg (h.layer_size A τ p.R.f).le h.layer.le) h.rate.2
  have hd := g.diagonalCost_nn c₀.budget4.scalar.1.1
  have hb := mul_le_of_le_one_left
    (by positivity : 0 ≤ (64*diagonalCost p C D₀+1)*layerTime p e j^2) h.rate.2
  rw [abs_mul,abs_of_pos h.rate.1,layerMass]
  linarith only [ha,hf,hb,mul_le_mul_of_nonneg_left hg h.rate.1.le]

end WaveLaunch

end FoldManifolds
