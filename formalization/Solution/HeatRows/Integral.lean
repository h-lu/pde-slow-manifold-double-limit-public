module
public import Solution.HeatRows.Block
public import Solution.Variation.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated forcing bounds for subintervals with either orientation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}

variable {φ ψ : ℝ → ℝ}

namespace Area

theorem vector (h : Area l u B φ) (hτ : τ ∈ Icc l u) (ht : t ∈ Icc l u)
    (hf : ∀ r ∈ uIcc τ t, ‖f r‖ ≤ φ r) : ‖∫ r in τ..t, f r‖ ≤ B := by
  have hi : IntervalIntegrable φ volume τ t := (h.cont.mono (uIcc_subset_Icc hτ ht)).intervalIntegrable
  have hb := h.restrict hτ ht
  rcases le_total τ t with hs|hs
  · rw [inf_eq_left.mpr hs,sup_eq_right.mpr hs] at hb
    rw [uIcc_of_le hs] at hf
    exact (intervalIntegral.norm_integral_le_of_norm_le hs
      (Eventually.of_forall fun r hr => hf r (Ioc_subset_Icc_self hr)) hi).trans hb
  · rw [inf_eq_right.mpr hs,sup_eq_left.mpr hs] at hb
    rw [uIcc_of_ge hs] at hf
    rw [intervalIntegral.integral_symm,norm_neg]
    exact (intervalIntegral.norm_integral_le_of_norm_le hs
      (Eventually.of_forall fun r hr => hf r (Ioc_subset_Icc_self hr)) hi.symm).trans hb


theorem majorize (h : Area l u B φ) (hu : l ≤ u)
    (hc : ContinuousOn ψ (Icc l u)) (hf : ∀ t ∈ Icc l u, ψ t ∈ Icc 0 (φ t)) :
    Area l u B ψ := by
  refine ⟨hc,fun t ht => (hf t ht).1,?_⟩
  exact (intervalIntegral.integral_mono_on hu (hc.intervalIntegrable_of_Icc hu)
    (h.cont.intervalIntegrable_of_Icc hu) (fun t ht => (hf t ht).2)).trans h.cost

theorem nonneg (h : Area l u B φ) (hu : l ≤ u) : 0 ≤ B :=
  (intervalIntegral.integral_nonneg hu h.nn).trans h.cost

theorem exponential (hd : 0 < d) (l u : ℝ) :
    Area l u (1/d) (fun t => Real.exp (-d*(t-l))) := by
  have hc : Continuous (fun t => Real.exp (-d*(t-l))) := by fun_prop
  have ht (t : ℝ) : HasDerivAt (fun s => -(1/d)*Real.exp (-d*(s-l)))
      (Real.exp (-d*(t-l))) t := by
    have hi := exp_primitive (-d) (-(1/d)) l t
    rwa [neg_mul_neg,mul_one_div_cancel hd.ne',one_mul] at hi
  refine ⟨hc.continuousOn,fun _ _ => (Real.exp_pos _).le,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t)
    (hc.intervalIntegrable _ _),sub_self,mul_zero,Real.exp_zero,mul_one]
  linarith only [mul_nonneg (by positivity : 0 ≤ 1/d) (Real.exp_pos (-d*(u-l))).le]

end Area

end FoldManifolds

