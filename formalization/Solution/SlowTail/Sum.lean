module
public import Solution.SlowTail.Backward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A weighted sum of principal rows and square-summable remainders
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
variable {k₀ z z' : ℕ} {G₀ : ℕ → Path} {U V₀ D₀ C₀ c a₀ : ℝ}
  {f' : Frame} {ν : ℕ → ℝ} {x₀ f₀ : ℝ → X} {y₀ : X}

def blockCoeff (p : Data) := (seriesConstant p+1)*lengthFactor p

theorem blockCoeff_pos (p : Data) : 0 < blockCoeff p :=
  mul_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos) (lengthFactor_pos p)

theorem sum_increments (hh : 1/2 < p.h) (hm : 0 < m) (hU : 0 ≤ U)
    (v : X) (y : ℕ → E)
    (hy : ∀ j ∈ Ico m r, ‖y j‖ ≤ U*|v j| ∧
      ‖y j-selectedSlow j (y j)‖ ≤ rowDecay p j * (U*|v j|)) :
    ‖∑ j ∈ Finset.Ico m r, y j‖ ≤ (seriesConstant p+1)*(U*‖v‖) := by
  have hs := (SquareBound.vector v m r).scale hU
  have hi := SquareBound.decay hh hm r
  have h₁ : ‖∑ j ∈ Finset.Ico m r, selectedSlow j (y j)‖ ≤ U*‖v‖ := by
    apply le_of_sq_le_sq _ hs.nn
    rw [selectedSlow_sum]
    exact (hs.mono le_rfl (g := fun j => |(y j).snd j|) fun j hj =>
      ⟨abs_nonneg _,(coord_le _ _).trans ((WithLp.norm_snd_le _ _).trans (hy j hj).1)⟩).sum
  have h₂ : ‖∑ j ∈ Finset.Ico m r, (y j-selectedSlow j (y j))‖ ≤
      seriesConstant p*(m:ℝ)^(-deltaH p)*(U*‖v‖) := by
    have h₀ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico m r) (rowDecay p) (fun j => U*|v j|)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj =>
      (hy j (Finset.mem_Ico.mp hj)).2)).trans (le_of_sq_le_sq ?_ (mul_nonneg hi.nn hs.nn)))
    rw [mul_pow]
    exact h₀.trans (mul_le_mul hi.sum hs.sum (by positivity) (sq_nonneg _))
  rw [Finset.sum_sub_distrib] at h₂
  have h₃ := Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hm)
    (neg_nonpos.mpr (deltaH_pos p hh).le)
  rw [add_mul,one_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h₂.trans ?_) h₁)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _) h₃) hs.nn

theorem partialPath_diff (Z : Path) (G : ℕ → Path) (hr : m ≤ r) (t : ℝ) :
    partialPath Z G r t - partialPath Z G m t = ∑ j ∈ Finset.Ico m r, G j t := by
  rw [partialPath,partialPath,Pi.add_apply,Pi.add_apply,Finset.sum_apply,Finset.sum_apply,
    add_sub_add_left_eq_sub,Finset.sum_Ico_eq_sub _ hr]

end FoldManifolds

