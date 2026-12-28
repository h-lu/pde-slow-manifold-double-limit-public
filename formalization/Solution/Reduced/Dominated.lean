module
public import Solution.Reduced.CompactRows
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong convergence from coordinate convergence and a single square-summable bound
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem tendsto_dominated_rows {T : Type*} {l : Filter T} {w : T → X} {x B : X}
    (hw : ∀ᶠ t in l, ∀ j, |w t j| ≤ B j) (hx : ∀ j, |x j| ≤ B j)
    (h : ∀ j, Tendsto (fun t => w t j) l (𝓝 (x j))) : Tendsto w l (𝓝 x) := by
  let f := fun t j => (w t j - x j)^2
  have ht : Tendsto (fun t => ∑' j, f t j) l (𝓝 (∑' _j : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence ((hasSum_sq B).summable.mul_left (2^2))
    · intro j
      simpa using ((h j).sub_const (x j)).pow 2
    · filter_upwards [hw] with t ht
      intro j
      unfold f
      rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
      apply sq_le_sq.mpr
      exact (abs_sub _ _).trans ((add_le_add (ht j) (hx j)).trans
        (by rw [two_mul]; exact le_abs_self _))
  rw [tsum_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr (fun t => ?_)
  have he := hasSum_sq (w t - x)
  simp only [lp.coeFn_sub,Pi.sub_apply] at he
  exact (congrArg Real.sqrt he.tsum_eq).trans (Real.sqrt_sq (norm_nonneg _))


end FoldManifolds

