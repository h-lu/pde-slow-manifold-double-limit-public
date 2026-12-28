module
public import Solution.Continuation.Factor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging the logarithmic estimate along fast coordinate segments
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {l u τ t r k B H z θ : ℝ} {a f v g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}

theorem RowFactor.scale (h : RowFactor l u k H a) (hH : 1 ≤ H) (hθ : θ ∈ Icc (0:ℝ) 1) :
    RowFactor l u k H (fun r => θ * a r) := by
  refine ⟨continuousOn_const.fun_mul h.cont,fun τ hτ t ht hd => ?_⟩
  have hp := zero_lt_one.trans_le hH
  have hi := (h.cont.mono (uIcc_subset_Icc hτ ht)).intervalIntegrable (μ := volume)
  have hx := (Real.le_log_iff_exp_le hp).mpr (h.cost _ hτ _ ht hd)
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at hx
  apply (Real.le_log_iff_exp_le hp).mp
  rw [intervalIntegral.integral_sub (hi.const_mul θ) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hx hθ.1,
    mul_le_of_le_one_left (Real.log_nonneg hH) hθ.2,
    mul_le_of_le_one_left hd.sign hθ.2]

theorem RowFactor.average (hH : 1 ≤ H) (hlu : l ≤ u)
    (hc : ContinuousOn (Function.uncurry c) (Icc l u ×ˢ univ))
    (h : ∀ s, RowFactor l u k H (fun r => c r s)) :
    RowFactor l u k H (fun r => ∫ s in (0:ℝ)..1, c r s) := by
  let d := fun r => c (projIcc l u hlu r).val
  have hd : Continuous (Function.uncurry d) :=
    hc.comp_continuous (f := fun x : ℝ × ℝ => ((projIcc l u hlu x.1).val,x.2))
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
      (fun x => ⟨(projIcc _ _ hlu x.1).property,trivial⟩)
  refine ⟨?_,fun τ hτ t ht hdir => ?_⟩
  · have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hd 0 1
    refine hi.continuousOn.congr fun r hr => ?_
    simp only [d,projIcc_of_mem hlu hr]
  let F := fun r s => d r s - k
  have hF : Continuous (Function.uncurry F) := hd.sub continuous_const
  have hp := zero_lt_one.trans_le hH
  apply (Real.le_log_iff_exp_le hp).mp
  have he : (∫ r in τ..t, ((∫ s in (0:ℝ)..1, c r s) - k)) =
      ∫ r in τ..t, ∫ s in (0:ℝ)..1, F r s := by
    apply intervalIntegral.integral_congr
    intro r hr
    have h₁ : Continuous (d r) := hd.comp (continuous_const.prodMk continuous_id')
    dsimp only [F]
    rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp [d,projIcc_of_mem hlu (uIcc_subset_Icc hτ ht hr)]
  have hs : IntegrableOn (Function.uncurry F) (uIoc τ t ×ˢ uIoc 0 1) :=
    (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [he,intervalIntegral_intervalIntegral_swap hs]
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun s r => F r s) (hF.comp continuous_swap) τ t
  refine (intervalIntegral.integral_mono_on zero_le_one (hi.intervalIntegrable _ _)
    (intervalIntegrable_const (c := Real.log H)) ?_).trans_eq (by simp)
  intro s _
  apply (Real.le_log_iff_exp_le hp).mpr
  refine le_of_eq_of_le (congrArg Real.exp (intervalIntegral.integral_congr ?_))
    ((h s).cost _ hτ _ ht hdir)
  intro r hr
  simp only [F,d,projIcc_of_mem hlu (uIcc_subset_Icc hτ ht hr)]

end FoldManifolds
