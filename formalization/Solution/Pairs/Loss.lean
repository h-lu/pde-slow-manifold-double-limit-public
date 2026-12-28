module
public import Solution.Pairs.Independence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial loss in the small parameter for the common integrals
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

def scaleCost (p : Data) := 16/μ p 1
def layerCost (p : Data) (C D₀ L : ℝ) :=
  64+(128*diagonalCost p C D₀+2)*scaleCost p^2*L
def testCost (p : Data) (C D₀ L : ℝ) := inverseRow p 0*L+
  averageCost p C D₀ * (1+scaleCost p)*layerCost p C D₀ L

def pairSignal (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (j : ℕ) (t : ℝ) :=
  |ellipticPair p j j|+|diagonalIntegral p n e τ A k j p.R.f t|+
    |e*diagonalIntegral p n e τ A k j p.R.g t|

namespace HighZone
variable (h : HighZone p C e j)
include h

theorem scale_pos : 0 < scaleCost p := div_pos (by norm_num) (μ_pos p h.length Nat.one_pos)

theorem exact_layer : e*layerTime p e j = scaleCost p*spacing j^2 := by
  rw [scaleCost,div_mul_eq_mul_div,eq_div_iff (μ_pos p h.length Nat.one_pos).ne']
  linarith only [h.rescale]

theorem total_layer : e*(spacing j+layerTime p e j) ≤ (1+scaleCost p)*spacing j := by
  rw [mul_add,h.exact_layer,add_mul,one_mul]
  exact add_le_add (mul_le_of_le_one_left h.spacing_pos.le h.rate.2)
    (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_left h.spacing_pos.le h.spacing_le) h.scale_pos.le)

theorem layer_four (hs : EllipticScale p j L) :
    e^2*layerTime p e j^2 ≤ scaleCost p^2*L*|ellipticPair p j j| := by
  rw [← mul_pow,h.exact_layer,mul_pow,← pow_mul,mul_assoc (scaleCost p^2)]
  exact mul_le_mul_of_nonneg_left hs.floor (sq_nonneg _)

end HighZone

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

variable (d₀ : CubicForces p l K b C M D₀ H) (h : HighZone p C e j)
  (hL : 0 < L)
include d₀ h hL

omit h in
theorem layerCost_pos : 0 < layerCost p C D₀ L := by
  have := g.diagonalCost_nn d₀.budget4.scalar.1.1
  unfold layerCost; positivity

theorem testCost_pos : 0 < testCost p C D₀ L := by
  have ha := g.domain.sections.inverse_pos 0
  have hb := g.trace_nn d₀.budget4.scalar.1.1
  have hc := g.transport_nn d₀.budget4.scalar.1.1
  have hd := h.scale_pos
  have he := g.layerCost_pos d₀ hL
  unfold testCost averageCost; positivity

theorem scaled_mass (hs : EllipticScale p j L) (hk : keeps n j)
    (ht : t ∈ Icc τ T) (hu : layerTime p e j ≤ t-τ) :
    e^3*(layerMass p A e τ j*layerTime p e j) ≤
      layerCost p C D₀ L * pairSignal p n e τ A k j t := by
  let X := |ellipticPair p j j|
  let Y := |diagonalIntegral p n e τ A k j p.R.f t| +
          |e*diagonalIntegral p n e τ A k j p.R.g t|
  let D := 128*diagonalCost p C D₀+2
  have hd : 0 ≤ D := by have := g.diagonalCost_nn d₀.budget4.scalar.1.1; unfold D; positivity
  have hy : 0 ≤ Y := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hx : 0 ≤ X := abs_nonneg _
  have hd₀ := g.mass_estimate h hk ht d₀ hu
  change _ ≤ 64*Y + D*layerTime p e j^2 at hd₀
  rw [show pairSignal p n e τ A k j t = X+Y from add_assoc _ _ _]
  have hb : e^2*layerTime p e j^2 ≤ scaleCost p^2*L*X := h.layer_four hs
  change _ ≤ (64+D*scaleCost p^2*L)*(X+Y)
  linarith only [mul_le_mul_of_nonneg_left hd₀ (sq_nonneg e),
    mul_le_mul_of_nonneg_left hb hd,hx,
    show 0 ≤ D*scaleCost p^2*L*Y by positivity,
    mul_le_of_le_one_left hy (pow_le_one₀ h.rate.1.le h.rate.2 (n := 2))]

end WaveLaunch

end FoldManifolds
