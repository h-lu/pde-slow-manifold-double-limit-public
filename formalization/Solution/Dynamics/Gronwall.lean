module
public import Solution.Dynamics.Heat
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of continuous energies using interior derivatives
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {l u t k A : ℝ} {x f : ℝ → ℝ}

theorem integral_primitive (h : l ≤ u) (hf : ContinuousOn f (Icc l u)) (A : ℝ) :
    let H := fun s => A + ∫ r in l..s, f r
    H l = A ∧ ContinuousOn H (Icc l u) ∧ ∀ s ∈ Ioo l u, HasDerivAt H (f s) s := by
  intro H
  have hx : Heat 0 l u H f := by intro s _; simp [H]
  refine ⟨by simp [H],?_,fun s hs => by simpa using hx.ode hf hs⟩
  have hv : ContinuousOn f (uIcc l u) := by rwa [uIcc_of_le h]
  have hc := intervalIntegral.continuousOn_primitive_interval
    (hv.integrableOn_uIcc (μ := volume))
  rw [uIcc_of_le h] at hc
  exact continuousOn_const.add hc

theorem le_of_nonpos_deriv (hx : ContinuousOn x (Icc l u))
    (hf : ∀ s ∈ Ioo l u, ∃ d ≤ 0, HasDerivAt x d s)
    (ht : t ∈ Icc l u) : x t ≤ x l := by
  have hm : AntitoneOn x (Icc l u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hx
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_,_,hd⟩ := hf s hs
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨d,hd,hx⟩ := hf s hs
      exact hx.deriv.trans_le hd
  exact hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

theorem le_integral_of_deriv (hx : ContinuousOn x (Icc l u)) (hf : ContinuousOn f (Icc l u))
    (hd : ∀ s ∈ Ioo l u, ∃ d ≤ f s, HasDerivAt x d s)
    (ht : t ∈ Icc l u) : x t ≤ x l + ∫ r in l..t, f r := by
  obtain ⟨h₀,hc,hi⟩ := integral_primitive (ht.1.trans ht.2) hf (x l)
  have he := le_of_nonpos_deriv (hx.sub hc) (t := t) (fun s hs => by
    obtain ⟨d,hd',hx'⟩ := hd s hs
    exact ⟨_,sub_nonpos.mpr hd',hx'.sub (hi s hs)⟩) ht
  simp only [Pi.sub_apply,h₀,sub_self,sub_nonpos] at he
  exact he

theorem gronwall_of_deriv (hx : ContinuousOn x (Icc l u))
    (hd : ∀ s ∈ Ioo l u, ∃ d ≤ k*x s, HasDerivAt x d s)
    (ht : t ∈ Icc l u) : x t ≤ Real.exp (k*(t-l))*x l := by
  have hc : Continuous (fun r => Real.exp (-k*r)) := (continuous_const.mul continuous_id').rexp
  have h := le_of_nonpos_deriv (hc.continuousOn.mul hx) (t := t) (fun s hs => by
    obtain ⟨d,hd',hx'⟩ := hd s hs
    exact ⟨_,by nlinarith [mul_le_mul_of_nonneg_left hd' (Real.exp_pos (-k*s)).le],
      (exp_rate_deriv (-k) s).mul hx'⟩) ht
  have ht' := mul_le_mul_of_nonneg_left h (Real.exp_pos (k*t)).le
  simp only [Pi.mul_apply,← mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul]
    at ht'
  rw [show k*(t-l) = k*t + -(k*l) by ring]
  exact ht'

theorem gronwall_integral (hk : 0 ≤ k) (hx : ContinuousOn x (Icc l u))
    (hi : ∀ t ∈ Icc l u, x t ≤ A + ∫ s in l..t, k*x s) (ht : t ∈ Icc l u) :
    x t ≤ Real.exp (k*(t-l))*A := by
  obtain ⟨h₀,hc,hd⟩ := integral_primitive (ht.1.trans ht.2) (hx.const_mul k) A
  have he := gronwall_of_deriv (k := k) hc (fun s hs =>
    ⟨_,mul_le_mul_of_nonneg_left (hi s (Ioo_subset_Icc_self hs)) hk,hd s hs⟩) ht
  dsimp only at h₀
  rw [h₀] at he
  exact (hi t ht).trans he

theorem Heat.energy (hx : Heat k l u x f) (hk : 0 ≤ k)
    (hf : ContinuousOn f (Icc l u)) (ht : t ∈ Ioo l u) :
    ∃ d ≤ x t ^ 2 + f t ^ 2, HasDerivAt (fun s => x s ^ 2) d t := by
  refine ⟨_,?_,(hx.ode hf ht).fun_pow 2⟩
  norm_num
  nlinarith [mul_nonneg hk (sq_nonneg (x t)),sq_nonneg (x t-f t)]


end FoldManifolds
