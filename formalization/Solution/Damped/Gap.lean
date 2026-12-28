module
public import Solution.Relative.Family
public import Solution.FixedPath.Times
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The unused part of a spectral gap absorbs a fixed growth rate
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {O U Λ Q₀ d₀ C₀ : ℝ}

theorem wide_barrier (hL : 0 < p.L) (hB : 1 ≤ p.B) (L : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ j ≥ J p e, L ≤ bandWidth p e j := by
  have hp := μ_pos p hL (by decide : 0 < 1)
  filter_upwards [self_mem_nhdsWithin,absorb_inverse_power (4*L/μ p 1) 1 hB]
    with e he hJ j hj
  change 0 < e at he
  have hx := (hJ.trans (J_lower p e)).trans (Nat.cast_le.mpr hj)
  rw [Real.rpow_neg_one] at hx
  field_simp at hx
  unfold bandWidth
  linarith only [hx]

theorem pulse_past (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j) (ht : t ≤ τ)
    (hR : R ≤ bandWidth p e j) :
    tilt p e τ j t ≤ pulse (bandWidth p e j) τ t *
      (pulse R τ t * pastWeight p e τ (j-1) t) := by
  have hs : 2*bandWidth p e j ≤ slowRate p e j - slowRate p e (j-1) := by
    have h := Nat.one_le_cast (α := ℝ) |>.mpr hj
    have hu := μ_pos p hL (by decide : 0 < 1)
    rw [slowRate,slowRate,μ_eq_mul_sq p j,μ_eq_mul_sq p (j-1),
      Nat.cast_sub hj,Nat.cast_one,bandWidth]
    linarith only [mul_le_mul_of_nonneg_left h (mul_pos hu he).le,mul_pos hu he]
  rw [pastWeight_past p he.le _ ht,pulse,pulse,tilt,tilt,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp,abs_of_nonpos (sub_nonpos.mpr ht)]
  linarith only [mul_le_mul_of_nonpos_right hs (sub_nonpos.mpr ht),
    mul_le_mul_of_nonpos_right hR (sub_nonpos.mpr ht)]

def bandFactor (p : Data) (e R : ℝ) := Real.exp (R*stepLength p e)

theorem bandFactor_pos (p : Data) (e R : ℝ) : 0 < bandFactor p e R := Real.exp_pos _

theorem pulse_span (hτ : τ ∈ stepInterval p e) (ht : t ∈ stepInterval p e)
    (hR : 0 ≤ R) : 1 ≤ bandFactor p e R * pulse R τ t := by
  rw [bandFactor,pulse,← Real.exp_add,Real.one_le_exp_iff]
  have hd : |t-τ| ≤ stepLength p e := abs_sub_le_iff.mpr
    ⟨sub_le_sub ht.2 hτ.1,sub_le_sub hτ.2 ht.1⟩
  linarith only [mul_le_mul_of_nonneg_left hd hR]

end FoldManifolds

