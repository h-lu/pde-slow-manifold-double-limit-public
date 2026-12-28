module
public import Solution.Pairs.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Accuracy of the three low tests on the common scale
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

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

variable (d₀ : CubicForces p l K b C M D₀ H) (h : HighZone p C e j)
  (hL : 0 < L) (hs : EllipticScale p j L) (hk' : keeps n j)
include d₀ h hL hs hk'

theorem comparison (hi : Neighbors i j) (hk : keeps n i) (hk₀ : keeps n m)
    (hm : m ≤ 2) (ht : t ∈ Icc τ T) (hu : u ∈ Icc τ T)
    (hu' : layerTime p e j ≤ u-τ) (htu : |t-u| ≤ spacing j*layerTime p e j) :
    e^4*|pairTest p n e τ A k i j m t -
        lowTest p m (ellipticPair p j j) (diagonalIntegral p n e τ A k j p.R.f u)
          (e*diagonalIntegral p n e τ A k j p.R.g u)| ≤
      testCost p C D₀ L*spacing j*pairSignal p n e τ A k j u := by
  let Z := spacing j
  let X := layerTime p e j
  let V := pairSignal p n e τ A k j u
  let Ω := ellipticPair p j j
  let U := ellipticPair p i j
  let S := layerMass p A e τ j
  have hz : 0 < Z := h.spacing_pos
  have hx : 0 < X := h.layer
  have he := h.rate.1
  have hw : |Ω| ≤ V := (le_add_of_nonneg_right (abs_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))
  have ha : e^4*|inverseRow p m*(U-Ω)| ≤ inverseRow p 0 * L * Z * V := by
    have hr := g.domain.sections
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ he.le h.rate.2)).trans ?_
    rw [abs_mul,abs_of_pos (hr.inverse_pos _)]
    have hh : |U-Ω| ≤ L*Z*V := (hs.neighbor i hi).trans
      (mul_le_mul_of_nonneg_left hw (mul_nonneg hL.le hz.le))
    exact (mul_le_mul (hr.inverse_le _) hh (abs_nonneg _)
      (hr.inverse_pos _).le).trans_eq (by ring)
  let I := ∫ s in τ..t, rowIntegrand p n e τ A k i j m s
  let F := diagonalIntegral p n e τ A k j p.R.f u
  let G := e*diagonalIntegral p n e τ A k j p.R.g u
  have hI : |I-(F-entryLine p m*G)| ≤ averageCost p C D₀ * (Z+X) * S * X :=
    g.compare_trace d₀ h hk' hk₀ hi hk hm ht hu htu
  have hS : e^3*(S*X) ≤ layerCost p C D₀ L * V := g.scaled_mass d₀ h hL hs hk' hu hu'
  have hT : e*(Z+X) ≤ (1+scaleCost p)*Z := h.total_layer
  have hs' : 0 < S := h.mass _ _
  have hA : 0 ≤ averageCost p C D₀ :=
    add_nonneg (g.transport_nn d₀.budget4.scalar.1.1) (g.trace_nn d₀.budget4.scalar.1.1)
  have h' := mul_le_mul hT hS (by positivity) (by have := h.scale_pos; positivity)
  change e^4*|inverseRow p m*U+I-(inverseRow p m*Ω+F-entryLine p m*G)| ≤ _*Z*V
  rw [show inverseRow p m*U+I-(inverseRow p m*Ω+F-entryLine p m*G) =
    inverseRow p m*(U-Ω)+(I-(F-entryLine p m*G)) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ e^4)).trans ?_
  unfold testCost
  linarith only [ha,mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ e^4),
    mul_le_mul_of_nonneg_left h' hA]

end WaveLaunch

end FoldManifolds
