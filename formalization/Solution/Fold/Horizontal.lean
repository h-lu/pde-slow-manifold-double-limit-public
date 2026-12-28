module
public import Solution.Fold.ZeroPlan
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontal derivatives and cancellation of the mixed term at constant fields
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def horizontal (f : D → ℝ) (x : D) := fderiv ℝ f x (par 1 0)

variable {A Z C a : ℝ} {z : W} {f : D → ℝ} {k : ℕ} {S : Set D}

theorem JetBounds.horizontal (h : JetBounds S (k+1) C f) :
    JetBounds S k C (FoldManifolds.horizontal f) := by
  let T := ContinuousLinearMap.apply ℝ ℝ (par 1 0)
  have ht : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
    simpa only [time_norm,abs_one,mul_one,one_mul] using! g.le_opNorm (par 1 0)
  exact (h.derivative.map T).mono le_rfl (mul_le_of_le_one_left h.nn ht)

theorem horizontal_deriv (h : JetBounds S (k+1) C f) (hx : par a z ∈ S) :
    HasDerivAt (fun t => f (par t z)) (horizontal f (par a z)) a :=
  (h.hasFDerivAt hx).comp_hasDerivAt a (par_hasDerivAt _ _)

theorem horizontal_twice (h : JetBounds (meanDomain A Z) (k+2) C f)
    (ha : |a| < A) (hz : ‖z‖ < Z) :
    iteratedDeriv 2 (fun t => f (par t z)) a = horizontal (horizontal f) (par a z) := by
  have hx : par a z ∈ meanDomain A Z := ⟨ha,hz⟩
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  apply HasDerivAt.deriv
  refine (horizontal_deriv h.horizontal hx).congr_of_eventuallyEq ?_
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with y hy
  exact (horizontal_deriv h (show par y z ∈ meanDomain A Z from ⟨hy,hz⟩)).deriv

namespace ZeroPlan
variable {p : Data} {K : ℝ} {d : FrozenPlan p K} (h : ZeroPlan d)
include h

theorem slope_flat (n : ℕ) (ha : |a| < d.A) :
    horizontal (d.B n) (par a 0) = deriv d.b a := by
  refine (HasDerivAt.deriv ((horizontal_deriv (h.jets n) (h.flat_mem ha)).congr_of_eventuallyEq
    (f₁ := d.b) ?_)).symm
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with x hx
  exact (h.flat n hx).symm

theorem curvature_flat (n : ℕ) (ha : |a| < d.A) :
    horizontal (horizontal (d.B n)) (par a 0) = iteratedDeriv 2 d.b a := by
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  refine (HasDerivAt.deriv ((horizontal_deriv (h.jets n).horizontal
    (h.flat_mem ha)).congr_of_eventuallyEq (f₁ := deriv d.b) ?_)).symm
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with x hx
  exact (h.slope_flat n hx).symm

theorem mixed_zero (n : ℕ) (ha : |a| < d.A) (z : W) :
    fderiv ℝ (horizontal (d.B n)) (par a 0) (par 0 z) = 0 := by
  have hf := (h.jets n).derivative.hasFDerivAt (h.flat_mem ha)
  let T := ContinuousLinearMap.apply ℝ ℝ (par 1 0)
  let R := ContinuousLinearMap.apply ℝ ℝ (par 0 z)
  have hh := T.hasFDerivAt.comp (par a 0) hf
  have he := (R.hasFDerivAt.comp (par a 0) hf).comp_hasDerivAt a (par_hasDerivAt a 0)
  have hd := he.unique ((hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq (by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with y hy
    exact h.fluctuation_derivative n hy z))
  have hsym := ((h.jets n).smooth _ (h.flat_mem ha)).isSymmSndFDerivAt
    (by norm_num)
  change fderiv ℝ (T ∘ fderiv ℝ (d.B n)) (par a 0) (par 0 z) = _
  rw [hh.fderiv]
  exact (hsym (par 0 z) (par 1 0)).trans hd

theorem slope_difference (n : ℕ) (ha : |a| < d.A) (hz : ‖z‖ < h.Z) :
    |horizontal (d.B n) (par a z) - deriv d.b a| ≤ h.C*‖z‖^2 := by
  have ht := (h.jets n).horizontal.remainder (meanDomain_convex _ _) (h.flat_mem ha)
    (show par a z ∈ meanDomain d.A h.Z from ⟨ha,hz⟩)
  rw [par_sub,sub_self,sub_zero,h.mixed_zero n ha,sub_zero,par_norm,
    h.slope_flat n ha,Real.norm_eq_abs] at ht
  exact ht

theorem curvature_difference (n : ℕ) (ha : |a| < d.A) (hz : ‖z‖ < h.Z) :
    |horizontal (horizontal (d.B n)) (par a z) - iteratedDeriv 2 d.b a| ≤ h.C*‖z‖ := by
  have ht := (h.jets n).horizontal.horizontal.diff (meanDomain_convex _ _) (h.flat_mem ha)
    (show par a z ∈ meanDomain d.A h.Z from ⟨ha,hz⟩)
  rw [par_sub,sub_self,sub_zero,par_norm,h.curvature_flat n ha,Real.norm_eq_abs] at ht
  exact ht

end ZeroPlan

end FoldManifolds
