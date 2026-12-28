module
public import Solution.Dynamics.Prefixes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duhamel identities and scalar differential equations at both diffusivities
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {k l t u : ℝ} {x f : ℝ → ℝ}

theorem heat_kernel_factor (k l t : ℝ) :
    Real.exp (-k*(t-l)) = Real.exp (-k*t)*Real.exp (k*l) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem heat_formula_iff :
    Heat k l u x f ↔ ∀ t ∈ Icc l u, x t = Real.exp (-k*t) *
      (Real.exp (k*l)*x l + ∫ r in l..t, Real.exp (k*r)*f r) := by
  unfold Heat
  simp_rw [mul_add, ← intervalIntegral.integral_const_mul,heat_kernel_factor k,
    mul_assoc]

theorem exp_rate_deriv (k t : ℝ) :
    HasDerivAt (fun r => Real.exp (k*r)) (Real.exp (k*t)*k) t := by
  simpa using ((hasDerivAt_id' t).const_mul k).exp

theorem Heat.ode (h : Heat k l u x f) (hf : ContinuousOn f (Icc l u)) (ht : t ∈ Ioo l u) :
    HasDerivAt x (-k*x t + f t) t := by
  let g := fun r => Real.exp (k*r)*f r
  have hg : ContinuousOn g (Icc l u) :=
    ((continuous_const.mul continuous_id').rexp.continuousOn).mul hf
  have ht' : Icc l u ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hi := intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) t ht)
    (hg.continuousAt ht')
  have hh := (exp_rate_deriv (-k) t).mul (hi.const_add (Real.exp (k*l)*x l))
  have he := hh.congr_of_eventuallyEq (show x =ᶠ[𝓝 t] _ from
    Filter.eventually_of_mem ht' fun r hr => heat_formula_iff.mp h r hr)
  refine (show _ = -k*x t + f t from ?_) ▸ he
  rw [heat_formula_iff.mp h t (Ioo_subset_Icc_self ht)]
  dsimp only [g]
  rw [← mul_assoc (Real.exp (-k*t)) (Real.exp (k*t)),← Real.exp_add,neg_mul,
    neg_add_cancel, Real.exp_zero]
  ring

theorem heat_of_ode (hx : ContinuousOn x (Icc l u)) (hf : ContinuousOn f (Icc l u))
    (hd : ∀ t ∈ Ioo l u, HasDerivAt x (-k*x t + f t) t) : Heat k l u x f := by
  refine heat_formula_iff.mpr ?_
  intro t ht
  have hi : Icc l t ⊆ Icc l u := Icc_subset_Icc_right ht.2
  have hc : Continuous (fun r => Real.exp (k*r)) := (continuous_const.mul continuous_id').rexp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => Real.exp (k*r)*x r)
    (f' := fun r => Real.exp (k*r)*f r) ht.1 (hc.continuousOn.mul (hx.mono hi))
    (fun r hr => by
      convert (exp_rate_deriv k r).mul (hd r ⟨hr.1,hr.2.trans_le ht.2⟩) using 1
      ring)
    ((hc.continuousOn.mul (hf.mono hi)).intervalIntegrable_of_Icc ht.1)
  rw [h,add_sub_cancel,← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul]

theorem Heat.restrict {a b : ℝ} (h : Heat k l u x f)
    (hx : ContinuousOn x (Icc l u)) (hf : ContinuousOn f (Icc l u))
    (ha : l ≤ a) (hb : b ≤ u) : Heat k a b x f :=
  heat_of_ode (hx.mono (Icc_subset_Icc ha hb)) (hf.mono (Icc_subset_Icc ha hb))
    (fun _ ht => h.ode hf (Ioo_subset_Ioo ha hb ht))

theorem Heat.difference {y g : ℝ → ℝ} (h : Heat k l u x f) (h' : Heat k l u y g)
    (hx : ContinuousOn x (Icc l u)) (hf : ContinuousOn f (Icc l u))
    (hy : ContinuousOn y (Icc l u)) (hg : ContinuousOn g (Icc l u)) :
    Heat k l u (x-y) (f-g) := by
  refine heat_of_ode (hx.sub hy) (hf.sub hg) ?_
  intro t ht
  convert (h.ode hf ht).sub (h'.ode hg ht) using 1
  simp only [Pi.sub_apply]
  ring

theorem Heat.reweight {a τ : ℝ} (h : Heat k l u x f)
    (hx : ContinuousOn x (Icc l u)) (hf : ContinuousOn f (Icc l u)) :
    Heat (k-a) l u (fun r => Real.exp (a*(r-τ))*x r) (fun r => Real.exp (a*(r-τ))*f r) := by
  have hc : Continuous (fun r => Real.exp (a*(r-τ))) :=
    (continuous_const.mul (continuous_id'.sub continuous_const)).rexp
  refine heat_of_ode (hc.continuousOn.mul hx) (hc.continuousOn.mul hf) ?_
  intro r hr
  have hd := (((hasDerivAt_id' r).sub_const τ).const_mul a).exp
  convert hd.mul (h.ode hf hr) using 1
  ring

theorem Heat.backward (h : Heat k l u x f) (ht : t ∈ Icc l u) :
    x l = Real.exp (k*(t-l))*x t - ∫ r in l..t, Real.exp (k*(r-l))*f r := by
  rw [h t ht,mul_add,← mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,
    Real.exp_zero,one_mul,add_sub_assoc,eq_comm,add_eq_left,sub_eq_zero,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring


end FoldManifolds
