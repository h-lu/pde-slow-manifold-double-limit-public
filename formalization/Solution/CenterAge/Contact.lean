module
public import Solution.CenterAge.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict negative displacement on a cone about the first mode
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {k : Critical} {d : Bounds} {Y a b α t T R η δ C e : ℝ} {z w : W}
  {n m : ℕ} {S : Family}

theorem SectionGraph.cone_delay (h : SectionGraph p Y n d k)
    (hh : 1/2 < p.h) (hπ : p.L = Real.pi) (hf : p.R.f = (quadratic 2).f)
    (hz : z ∈ ballN n d.Z) (ht : 0 < t) (hu : t ≤ 1/2)
    (hr : foldCost p d*t ≤ firstWeight p/20)
    (ha : ‖z-t • axis 0‖ ≤ t/16) :
    bf k z ≤ -(firstWeight p*t)^2/10 := by
  have hw := firstWeight_pos p
  have hC := foldCost_pos p d h.2.1
  have h₀ : ‖z‖ ≤ 17/16*t := by
    have hi := norm_le_norm_sub_add z (t • axis 0)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,norm_axis,mul_one] at hi
    linarith
  have h₁ : 9/10*t ≤ |z 0| := by
    have hi := (coord_le _ 0).trans ha
    rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply] at hi
    simp at hi
    linarith [(abs_le.mp hi).1,le_abs_self (z 0)]
  let v := vOf (bf k z) z
  let u := surface k (k.af z) v
  have h₂ : ‖lower p 0 u‖ ≤ 6/5*(firstWeight p*t) := by
    refine (h.retained_estimate hh hπ hf hz (by linarith)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₀ hw.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₀ 2) hC.le,
      mul_le_mul_of_nonneg_right hr ht.le,mul_pos hw ht]
  have h₃ : 9/10*(firstWeight p*t) ≤ ‖lower p 0 v‖ := by
    refine le_trans ?_ (retained_first p hh z (bf k z))
    linarith only [mul_le_mul_of_nonneg_left h₁ hw.le]
  have he : bf k z = ‖lower p 0 u‖^2 - 2*‖lower p 0 v‖^2 :=
    (vOf_zero_apply _ _).symm.trans (quadratic_retained_mean p hh (hπ.symm ▸ Real.pi_pos)
      hf (h.retained_fold hz).2.1)
  rw [he]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h₂ 2,
    pow_le_pow_left₀ (by positivity) h₃ 2,sq_nonneg (firstWeight p*t)]

end FoldManifolds
