module
public import Solution.Mixed.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential estimates with either orientation of the integration interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l u t τ a B : ℝ} {f : ℝ → V}

def expDistance (a τ t : ℝ) := Real.exp (a*|t-τ|)

theorem expDistance_pos (a τ t : ℝ) : 0 < expDistance a τ t := Real.exp_pos _

theorem expDistance_one (ha : 0 ≤ a) (τ t : ℝ) : 1 ≤ expDistance a τ t :=
  Real.one_le_exp_iff.mpr (mul_nonneg ha (abs_nonneg _))

theorem expDistance_bound (ha : 0 ≤ a) (hτ : τ ∈ Icc l u) (ht : t ∈ Icc l u) :
    expDistance a τ t ≤ Real.exp (a*(u-l)) := by
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hτ.2,ht.1],by linarith [hτ.1,ht.2]⟩) ha)

theorem exp_primitive (a B τ r : ℝ) : HasDerivAt (fun x => B * Real.exp (a*(x-τ)))
    (a*B*Real.exp (a*(r-τ))) r := by
  have hd := ((((hasDerivAt_id' r).sub_const τ).const_mul a).exp).const_mul B
  simpa only [mul_one,mul_left_comm,mul_comm,mul_assoc] using hd

theorem norm_integral_majorant (hb : 0 ≤ B)
    (hf : ∀ r ∈ uIcc τ t, ‖f r‖ ≤ a*B*expDistance a τ r) :
    ‖∫ r in τ..t, f r‖ ≤ B * expDistance a τ t := by
  rcases le_total τ t with ht|ht
  · let d := fun r => a*B*Real.exp (a*(r-τ))
    have hi := (show Continuous d by unfold d; fun_prop).intervalIntegrable (μ := volume) τ t
    rw [uIcc_of_le ht] at hf
    refine (intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun r hr =>
      by simpa only [d,expDistance,abs_of_nonneg (sub_nonneg.mpr hr.1.le)] using
        hf r (Ioc_subset_Icc_self hr)) hi).trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => exp_primitive a B τ r) hi,
      expDistance,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact sub_le_self _ (by positivity)
  · let d := fun r => a*B*Real.exp (-a*(r-τ))
    have hi := (show Continuous d by unfold d; fun_prop).intervalIntegrable (μ := volume) t τ
    rw [uIcc_of_ge ht] at hf
    rw [intervalIntegral.integral_symm,norm_neg]
    have hd (r : ℝ) : HasDerivAt (fun x => -B*Real.exp (-a*(x-τ))) (d r) r := by
      simpa only [neg_mul_neg,d] using exp_primitive (-a) (-B) τ r
    refine (intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun r hr =>
      by simpa only [d,expDistance,abs_of_nonpos (sub_nonpos.mpr hr.2),neg_mul,mul_neg] using
        hf r (Ioc_subset_Icc_self hr)) hi).trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi,
      expDistance,abs_of_nonpos (sub_nonpos.mpr ht),mul_neg,neg_mul a,neg_mul B,neg_mul B]
    simp only [neg_mul]
    linarith [mul_nonneg hb (Real.exp_pos (-(a*(τ-τ)))).le]

theorem norm_integral_decaying (ha : 0 < a) (hb : 0 ≤ B)
    (hf : ∀ r ∈ uIcc τ t, ‖f r‖ ≤ Real.exp (-a*|t-r|)*B) :
    ‖∫ r in τ..t, f r‖ ≤ B/a := by
  have hD := expDistance_pos a τ t
  have he : B/a = B/a / expDistance a τ t * expDistance a τ t :=
    (div_mul_cancel₀ _ hD.ne').symm
  refine (norm_integral_majorant (f := f) (τ := τ) (t := t) (B := B/a / expDistance a τ t)
    (by positivity) ?_).trans_eq he.symm
  intro r hr
  have hdist : |t-r| = |t-τ| - |r-τ| := by
    rcases le_total τ t with ht|ht
    · rw [uIcc_of_le ht] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg (sub_nonneg.mpr ht),
        abs_of_nonneg (sub_nonneg.mpr hr.1)]; ring
    · rw [uIcc_of_ge ht] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr.1),abs_of_nonpos (sub_nonpos.mpr ht),
        abs_of_nonpos (sub_nonpos.mpr hr.2)]; ring
  refine (hf r hr).trans_eq ?_
  rw [hdist,neg_mul,mul_sub,neg_sub,Real.exp_sub]
  unfold expDistance
  field_simp

theorem response_bound {f : ℝ → ℝ} {k : ℝ} (hd : 0 ≤ k*(t-τ))
    (hb : 0 ≤ B) (hf : ∀ r ∈ uIcc τ t, |f r| ≤ a*B*expDistance a τ r) (z : ℝ) :
    |response k τ z f t| ≤ |z| + B * expDistance a τ t := by
  have h (r : ℝ) (hr : r ∈ uIcc τ t) : |Real.exp (-k*(t-r))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_mul,neg_nonpos]
    rcases le_total τ t with ht|ht
    · rw [uIcc_of_le ht] at hr
      rcases le_total 0 k with hk|hk
      · exact mul_nonneg hk (sub_nonneg.mpr hr.2)
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr hr.1)]
    · rw [uIcc_of_ge ht] at hr
      rcases le_total k 0 with hk|hk
      · exact mul_nonneg_of_nonpos_of_nonpos hk (sub_nonpos.mpr hr.1)
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hr.2)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h _ left_mem_uIcc)
  · rw [← Real.norm_eq_abs]
    refine norm_integral_majorant hb (fun r hr => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h _ hr)).trans (hf _ hr)


end FoldManifolds
