module
public import Solution.Pairs.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar identity for the interaction transverse to the transported line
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

theorem WaveLaunch.integrand_cont (g : WaveLaunch p n l K b C M e τ T δ A k)
    (d : CubicForces p l K b C M D₀ H) (hi : 0 < i) (hj : 0 < j)
    (hk : keeps n i) (hk' : keeps n j) (hm : keeps n m) :
    ContinuousOn (rowIntegrand p n e τ A k i j m) (Icc τ T) :=
  (g.factor_cont hm).mul ((g.source_cont hi hj hk hk' d.budget4.scalar.1).sub
    ((g.ratio_line hm).cont.mul ((g.source_cont hi hj hk hk' d.budget4.scalar.2).const_mul _)))

namespace WavePair
variable (g : WavePair p n l K b C M e τ T δ N D₀ H A k i j Y)
include g

theorem transverse_ode (hm : keeps n m) (ht : t ∈ Ioo τ T) :
    HasDerivAt (transverse p n e τ A k m Y)
      (transverseRate p n e τ A k m t * transverse p n e τ A k m Y t +
        pairWeight p i j m * (waveSource p n e τ A k i j p.R.f t -
          waveRatio p n e τ A k m t * (e*waveSource p n e τ A k i j p.R.g t))) t := by
  have hh := (g.forced hm).normal (g.ratio_line hm) ht
  unfold transverseRate transverse
  convert hh using 1
  by_cases h : m = 0
  · simp [h,waveRatio,slowFactor]
  rw [slowFactor,ite_eq_right h]
  ring

theorem transverse_start (hm : keeps n m) :
    transverse p n e τ A k m Y τ = pairWeight p i j m*(inverseRow p m*ellipticPair p i j) := by
  rw [transverse,normalPart,g.seed_slow,g.seed_fast,ite_eq_left hm,mul_zero,sub_zero]; ring

theorem identity (hm : keeps n m) (ht : t ∈ Icc τ T) :
    normalWeight p n e τ A k m t * transverse p n e τ A k m Y t =
      pairWeight p i j m * pairTest p n e τ A k i j m t := by
  have hs (F : Scalar) (hf : ScalarBudget (l+4) b D₀ F) :=
    g.source_cont g.first g.second g.left g.right hf
  have hi := ((hs _ g.cubic.budget4.scalar.1).sub ((g.ratio_line hm).cont.mul
    ((hs _ g.cubic.budget4.scalar.2).const_mul e))).const_mul (pairWeight p i j m)
  have he : ContinuousOn (transverse p n e τ A k m Y) (Icc τ T) :=
    (g.forced hm).fst.sub ((g.ratio_line hm).cont.mul (g.forced hm).snd)
  rw [normalWeight,reverseGrowth_formula (g.normal_cont hm) hi he
    (fun _ hs => g.transverse_ode hm hs) ht,g.transverse_start hm,pairTest,mul_add,
    ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [rowIntegrand,normalWeight,Pi.sub_apply,Pi.mul_apply]
  ring

end WavePair

end FoldManifolds

