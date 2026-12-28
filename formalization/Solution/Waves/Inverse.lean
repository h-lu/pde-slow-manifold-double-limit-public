module
public import Solution.Waves.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The projected inverse of the elliptic linearization at the base point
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

def inverseRow (p : Data) (j : ℕ) := (μ p j-pb p)⁻¹
def inverseRoot (p : Data) (n : ℕ) (x : X) := pack fun j => inverseRow p j * P n x j

theorem rootSlope_mul (p : Data) (j : ℕ) : rootSlope p j = qb p*inverseRow p j :=
  div_eq_mul_inv _ _

namespace Sections
variable (hs : Sections p)
include hs

theorem inverse_pos (j : ℕ) : 0 < inverseRow p j :=
  inv_pos.mpr (sub_pos.mpr (hs.2.2.2.2.1.trans_le (μ_nonneg _ _)))

theorem inverse_le (j : ℕ) : inverseRow p j ≤ inverseRow p 0 := by
  unfold inverseRow
  rw [μ_zero,zero_sub]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (neg_pos.mpr hs.2.2.2.2.1) (by linarith [μ_nonneg p j])

theorem inverse_bound (n : ℕ) (x : X) (j : ℕ) :
    |inverseRow p j * P n x j| ≤ inverseRow p 0 * |x j| := by
  rw [abs_mul,abs_of_pos (hs.inverse_pos _),P_apply]
  exact mul_le_mul (hs.inverse_le _) (by split <;> simp) (abs_nonneg _) (hs.inverse_pos _).le

theorem inverse_coordinate (n : ℕ) (x : X) (j : ℕ) :
    inverseRoot p n x j = inverseRow p j * P n x j := by
  apply pack_apply
  apply (lp.memℓp (inverseRow p 0 • x)).mono'
  intro m
  simp only [Real.norm_eq_abs,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos (hs.inverse_pos _)]
  simpa only [abs_mul,abs_of_pos (hs.inverse_pos _)] using hs.inverse_bound n x m

theorem inverse_norm (n : ℕ) (x : X) : ‖inverseRoot p n x‖ ≤ inverseRow p 0*‖x‖ :=
  norm_le_of_coords_mul (hs.inverse_pos _).le fun j =>
    by rw [hs.inverse_coordinate]; exact hs.inverse_bound _ _ _

theorem inverse_eq {y : X} (hx : ∀ j, (μ p j-pb p)*z j = P n y j) :
    z = inverseRoot p n y := by
  refine eq_of_coords fun j => ?_
  rw [hs.inverse_coordinate,← hx,inverseRow,inv_mul_cancel_left₀
    (sub_pos.mpr (hs.2.2.2.2.1.trans_le (μ_nonneg p j))).ne']

theorem inverse_linear (n : ℕ) (x y : X) (a : ℝ) :
    inverseRoot p n x-a • inverseRoot p n y = inverseRoot p n (x-a • y) := by
  refine eq_of_coords fun j => ?_
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hs.inverse_coordinate,
    P_apply]
  split <;> ring

end Sections

end FoldManifolds
