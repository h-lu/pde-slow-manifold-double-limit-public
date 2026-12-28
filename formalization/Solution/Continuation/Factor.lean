module
public import Solution.Variation.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating factors for a forced row in its prescribed direction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {l u τ t r k B H z θ : ℝ} {a f v g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}

def Directed (k l u : ℝ) : Prop := if 0 ≤ k then l ≤ u else u ≤ l

structure RowFactor (l u k H : ℝ) (a : ℝ → ℝ) : Prop where
  cont : ContinuousOn a (Icc l u)
  cost : ∀ τ ∈ Icc l u, ∀ t ∈ Icc l u, Directed k τ t →
    Real.exp (∫ r in τ..t, (a r - k)) ≤ H

theorem edge_directed (ht : t ∈ Icc l u) (hr : r ∈ uIcc (edge l u k) t) :
    Directed k r t := by
  unfold edge at hr
  unfold Directed
  split
  next h => exact (show r ∈ Icc l t by
    simpa only [ite_eq_left h,uIcc_of_le ht.1] using hr).2
  next h => exact (show r ∈ Icc t u by
    simpa only [ite_eq_right h,uIcc_of_ge ht.2] using hr).1

theorem Directed.sign (h : Directed k l u) : 0 ≤ k * (u-l) := by
  unfold Directed at h
  split at h
  next hk => exact mul_nonneg hk (sub_nonneg.mpr h)
  next hk => exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hk) (sub_nonpos.mpr h)

theorem RowFactor.bound (ha : RowFactor l u k H a) (hH : 0 ≤ H)
    (hg : Area l u B g) (hv : ContinuousOn v (Icc l u)) (hf : ContinuousOn f (Icc l u))
    (he : ∀ r ∈ Icc l u, v r = response k (edge l u k) 0 f r)
    (hd : ∀ r ∈ Icc l u, |f r - a r * v r| ≤ g r)
    (ht : t ∈ Icc l u) : |v t| ≤ H * B := by
  have h := ht.1.trans ht.2
  have hτ := edge_mem h k
  have h₀ : v (edge l u k) = 0 := (he _ hτ).trans (response_initial _ _ _ _)
  have hh := heat_of_response hτ hf (x := v) (by rw [h₀]; exact he)
  let b := fun s => a s - k
  have hb : ContinuousOn b (Icc l u) := ha.cont.sub continuousOn_const
  let A := fun r => ∫ s in l..r, b s
  have hc : ContinuousOn A (Icc l u) := by
    have hi := intervalIntegral.continuousOn_primitive_interval (a := l) (b := u) (μ := volume)
      (f := b) (by rw [uIcc_of_le h]; exact hb.integrableOn_compact isCompact_Icc)
    rwa [uIcc_of_le h] at hi
  let w := fun r => Real.exp (A t - A r)
  have hw : ContinuousOn w (Icc l u) := (continuousOn_const.sub hc).rexp
  let G := fun r => w r * (f r - a r * v r)
  have hG : ContinuousOn G (Icc l u) := hw.fun_mul (hf.sub (ha.cont.fun_mul hv))
  have hy : Heat 0 l u (fun r => w r * v r) G := by
    refine heat_of_ode (hw.fun_mul hv) hG ?_
    intro r hr
    have hA := intervalIntegral.integral_hasDerivAt_right
      ((hb.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hb.mono Ioo_subset_Icc_self) r hr)
      (hb.continuousAt (Icc_mem_nhds hr.1 hr.2))
    have hw' : HasDerivAt w (w r * -b r) r := (hA.const_sub (A t)).exp
    convert hw'.mul (hh.ode hf hr) using 1
    dsimp only [G,b]
    ring
  have hx := hy.between hG hτ ht
  have ht' : w t = 1 := by simp only [w,sub_self,Real.exp_zero]
  simp only [response,ht',one_mul,h₀,mul_zero,neg_zero,zero_mul,Real.exp_zero,zero_add] at hx
  rw [hx,← Real.norm_eq_abs]
  refine (hg.mul hH).estimate hτ ht ?_
  intro r hr
  have hr' := uIcc_subset_Icc hτ ht hr
  have hw' : w r ≤ H := by
    have heq : A t - A r = ∫ s in r..t, b s := sub_eq_iff_eq_add'.mpr
      (intervalIntegral.integral_add_adjacent_intervals
        ((hb.mono (uIcc_subset_Icc (left_mem_Icc.mpr h) hr')).intervalIntegrable)
        ((hb.mono (uIcc_subset_Icc hr' ht)).intervalIntegrable)).symm
    rw [show w r = _ from congrArg Real.exp heq]
    exact ha.cost _ hr' _ ht (edge_directed ht hr)
  unfold G
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < w r from Real.exp_pos _)]
  exact mul_le_mul hw' (hd _ hr') (abs_nonneg _) hH

end FoldManifolds
