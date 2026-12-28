module
public import Solution.Raw.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The lifted differential at the entrance and throughout the stopped strip
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {t u T e R H K : ℝ} {g f : Chart}
  {x y v : D} {w z : W} {A : Col}

theorem clock_column (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hd : DifferentiableAt ℝ g (par t w))
    (hc : ∀ s ∈ Icc 0 T, bMean (g (par s w)) = clock p e s) :
    fderiv ℝ (bMean ∘ g) (par t w) (par 1 0) = -e := by
  have hf : DifferentiableAt ℝ (bMean ∘ g) (par t w) :=
    bMeanCL.differentiableAt.comp _ hd
  have h₁ := hf.hasFDerivAt.comp_hasDerivAt t (par_hasDerivAt t w)
  have h₂ : HasDerivAt (clock p e) (-e) t := by
    simpa only [mul_one,zero_sub] using!
      (hasDerivAt_const t p.b).sub ((hasDerivAt_id' t).const_mul e)
  have hu := uniqueDiffOn_Icc hT t ht
  exact ((h₁.hasDerivWithinAt).derivWithin hu).symm.trans
    ((h₂.hasDerivWithinAt.congr hc (hc t ht)).derivWithin hu)

theorem clock_regularLevel (hT : 0 < T) (he : 0 < e) (ht : t ∈ Icc 0 T)
    (hd : DifferentiableAt ℝ (base n f) (par t w))
    (hc : ∀ s ∈ Icc 0 T, bMean (base n f (par s w)) = clock p e s) :
    RegularLevel n f (par t w) bMean := by
  refine ⟨(-e)⁻¹ • par 1 0,by simp,?_⟩
  rw [map_smul,clock_column hT ht hd hc,smul_eq_mul,inv_mul_cancel₀ (neg_ne_zero.mpr he.ne')]

theorem label_line (x : D) (z : W) :
    HasDerivAt (fun a : ℝ => par x.fst (x.snd+a • z)) (par 0 z) 0 := by
  have he (a : ℝ) : par x.fst (x.snd+a • z) = x+a • par 0 z := by
    change _ = x+par (a*0) (a • z)
    rw [mul_zero]
    change _ = par x.fst x.snd + _
    rw [par_add,add_zero]
  simp_rw [he]
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (par 0 z)).const_add x

theorem label_chain (hd : DifferentiableAt ℝ g x) (z : W) :
    HasDerivAt (fun a : ℝ => g (par x.fst (x.snd+a • z))) (fderiv ℝ g x (par 0 z)) 0 :=
  (show HasFDerivAt g (fderiv ℝ g x) (par x.fst (x.snd+(0:ℝ) • z)) by
    simpa only [zero_smul,add_zero] using! hd.hasFDerivAt).comp_hasDerivAt 0 (label_line x z)

namespace ClockChart
variable (h : ClockChart p e T R g)
include h

theorem diff (hx : x ∈ strip T R) : DifferentiableAt ℝ g x :=
  (h.regular _ hx).differentiableAt one_ne_zero

theorem mean_label (hx : x ∈ strip T R) (z : W) :
    bMeanCL (fderiv ℝ g x (par 0 z)) = 0 := by
  have hi := bMeanCL.hasFDerivAt.comp_hasDerivAt 0 (label_chain (h.diff hx) z)
  have hc : ContinuousAt (fun t : ℝ => ‖x.snd+t • z‖) 0 := by fun_prop
  have he : (fun _ : ℝ => clock p e x.fst) =ᶠ[𝓝 (0:ℝ)]
      bMeanCL ∘ (fun a => g (par x.fst (x.snd+a • z))) := by
    filter_upwards [hc.eventually (gt_mem_nhds (by simpa using hx.2))] with a ha
    exact (h.mean (par x.fst (x.snd+a • z)) ⟨hx.1,ha⟩).symm
  exact (hi.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)

theorem mean_all (hx : x ∈ strip T R) (v : D) :
    bMeanCL (fderiv ℝ g x v) = -e*v.fst := by
  have hi := clock_column h.length hx.1 (h.diff hx) (fun _ ht => h.mean _ ⟨ht,hx.2⟩)
  have hc : bMeanCL (fderiv ℝ g x (par 1 0)) = -e := by
    change fderiv ℝ (⇑bMeanCL ∘ g) x (par 1 0) = -e at hi
    rw [(bMeanCL.hasFDerivAt.comp x (h.diff hx).hasFDerivAt).fderiv] at hi
    exact hi
  have hv : v = v.fst • par 1 0 + par 0 v.snd := by
    change v = par (v.fst*1) (v.fst • (0:W)) + _
    simp only [mul_one,smul_zero,par_add,add_zero,zero_add]; rfl
  conv_lhs => rw [hv,map_add,map_add,h.mean_label hx,add_zero,map_smul,map_smul,hc,smul_eq_mul,mul_comm]

theorem label_lower (hx : x ∈ strip T R) :
    ∃ H > 0, ∀ z : W, ‖z‖ ≤ H * ‖fderiv ℝ g x (par 0 z)‖ := by
  obtain ⟨H,hH,hh⟩ := h.slices
  refine ⟨H,hH,fun z => ge_of_tendsto
    ((label_chain (h.diff hx) z).tendsto_slope_zero_right.norm.const_mul H) ?_⟩
  have hc : ContinuousAt (fun t : ℝ => ‖x.snd+t • z‖) 0 := by fun_prop
  filter_upwards [(hc.eventually (gt_mem_nhds (by simpa using hx.2))).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht₀
  have hp : 0 < t := ht₀
  have hv := hh _ hx.1 _ _ ht hx.2
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hv
  simp only [zero_add,zero_smul,add_zero,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp]
  rw [mul_left_comm,le_inv_mul_iff₀ hp]
  exact hv

theorem split (hx : x ∈ strip T R) : Split (fderiv ℝ g x) := by
  obtain ⟨H,hH,hh⟩ := h.label_lower hx
  let A := fderiv ℝ g x
  have hp := h.rate
  refine split_of_bound (A := A) (K := e⁻¹+H*(1+‖A‖*e⁻¹)) (by positivity) (fun v => ?_)
  have ht : |v.fst| ≤ e⁻¹*‖A v‖ := by
    rw [le_inv_mul_iff₀ hp,← abs_of_pos hp,← abs_neg e,← abs_mul,← h.mean_all hx]
    exact (coord_le _ _).trans (WithLp.norm_snd_le _ _)
  have hu : ‖A (par 0 v.snd)‖ ≤ ‖A v‖ + ‖A‖*|v.fst| := by
    have he : par 0 v.snd = v-par v.fst 0 := by
      change _ = par v.fst v.snd - _
      rw [par_sub,sub_self,sub_zero]
    rw [he,map_sub,← par_time_norm]
    exact (norm_sub_le _ _).trans (add_le_add_right (A.le_opNorm _) _)
  refine (norm_par_le v.fst v.snd).trans ((add_le_add ht
    ((hh v.snd).trans (mul_le_mul_of_nonneg_left (hu.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) _)) hH.le))).trans_eq ?_)
  ring

end ClockChart

end FoldManifolds
