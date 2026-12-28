module
public import Solution.Scalar.Germ
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional derivatives and uniform estimates on the reaction cube
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

def eU : BoxPoint := (1,0,0)
def eV : BoxPoint := (0,1,0)

@[simp] theorem norm_eU : ‖eU‖ = 1 := by simp [eU]
@[simp] theorem norm_eV : ‖eV‖ = 1 := by simp [eV]

abbrev dFast (R : Reaction) := fderiv ℝ R.f
abbrev d2Fast (R : Reaction) := fderiv ℝ (dFast R)
def fu (R : Reaction) (x : BoxPoint) := dFast R x eU
def fv (R : Reaction) (x : BoxPoint) := dFast R x eV
def fuu (R : Reaction) (x : BoxPoint) := d2Fast R x eU eU

variable {R : Reaction} {a b C e v : ℝ} {x y : BoxPoint} {l : ℕ}

theorem smooth_dFast (hf : ContDiffAt ℝ ∞ R.f x) : ContDiffAt ℝ ∞ (dFast R) x :=
  hf.fderiv_right (by simp)

theorem hasDerivAt_fast_u (hf : ContDiffAt ℝ ∞ R.f (a,v,e)) :
    HasDerivAt (fun u => R.f (u,v,e)) (fu R (a,v,e)) a :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a (f := fun u => (u,v,e))
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a (v,e)))

theorem hasDerivAt_fast_v (hf : ContDiffAt ℝ ∞ R.f (a,v,e)) :
    HasDerivAt (fun z => R.f (a,z,e)) (fv R (a,v,e)) v :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v (f := fun z => (a,z,e))
    ((hasDerivAt_const v a).prodMk ((hasDerivAt_id v).prodMk (hasDerivAt_const v e)))

theorem hasDerivAt_fu_u (hf : ContDiffAt ℝ ∞ R.f (a,v,e)) :
    HasDerivAt (fun u => fu R (u,v,e)) (fuu R (a,v,e)) a := by
  have h := ((smooth_dFast hf).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    a (f := fun u => (u,v,e)) ((hasDerivAt_id a).prodMk (hasDerivAt_const a (v,e)))
  simpa only [map_zero, add_zero] using! h.clm_apply (hasDerivAt_const a eU)

theorem iteratedDeriv_u_eq (hf : ContDiffAt ℝ ∞ R.f (a,v,e)) :
    iteratedDeriv 2 (fun u => R.f (u,v,e)) a = fuu R (a,v,e) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, ← (hasDerivAt_fu_u hf).deriv]
  apply EventuallyEq.deriv_eq
  have h := ((hf.of_le (m := 1) (by simp)).eventually (by simp))
  have hc : ContinuousAt (fun u => (u,v,e)) a := by fun_prop
  filter_upwards [hc.eventually h] with u hu
  exact ((hu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
    (f := fun z => (z,v,e)) ((hasDerivAt_id u).prodMk (hasDerivAt_const u (v,e)))).deriv

theorem Admissible.jets {R : Reaction} (ha : Admissible R) :
    fu R 0 = 0 ∧ fv R 0 = -1 ∧ fuu R 0 = 2 := by
  obtain ⟨_,h₁,h₂,h₃⟩ := ha.normalization
  obtain ⟨b,hb,hf,_⟩ := ha
  have h := (hf (0,0,0) (by simpa using hb.le)).1
  rw [(hasDerivAt_fast_u h).deriv] at h₁
  rw [(hasDerivAt_fast_v h).deriv] at h₂
  rw [iteratedDeriv_u_eq h] at h₃
  exact ⟨h₁,h₂,h₃⟩

variable (hR : Budget l b C R) (hl : 3 ≤ l)
include hR hl

theorem Budget.f_bound (hx : x ∈ closedBall 0 b) {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k R.f x‖ ≤ C :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (hR.2.2.2 x hx k (hk.trans hl))

theorem Budget.d2_bound (hx : x ∈ closedBall 0 b) : ‖d2Fast R x‖ ≤ C := by
  rw [d2Fast, ← norm_iteratedFDeriv_one, dFast, norm_iteratedFDeriv_fderiv]
  exact hR.f_bound hl hx (by decide)

theorem Budget.d_lipschitz (hx : x ∈ closedBall 0 b) (hy : y ∈ closedBall 0 b) :
    ‖dFast R x - dFast R y‖ ≤ C * ‖x-y‖ := by
  exact (convex_closedBall (0 : BoxPoint) b).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun _ hz => (smooth_dFast (hR.2.2.1 _ hz).1).differentiableAt (by simp))
    (fun _ hz => hR.d2_bound hl hz) hy hx

theorem Budget.d2_lipschitz (hx : x ∈ closedBall 0 b) (hy : y ∈ closedBall 0 b) :
    ‖d2Fast R x - d2Fast R y‖ ≤ C * ‖x-y‖ := by
  refine (convex_closedBall (0 : BoxPoint) b).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := d2Fast R) (C := C) (fun z hz => ?_) (fun z hz => ?_) hy hx
  · have h : ContDiffAt ℝ ∞ (d2Fast R) z :=
      (smooth_dFast (hR.2.2.1 _ hz).1).fderiv_right (by simp)
    exact h.differentiableAt (by simp)
  · rw [← norm_iteratedFDeriv_one, d2Fast, norm_iteratedFDeriv_fderiv,
      dFast, norm_iteratedFDeriv_fderiv]
    exact hR.f_bound hl hz (by decide)

theorem Budget.fu_lipschitz (hx : x ∈ closedBall 0 b) (hy : y ∈ closedBall 0 b) :
    |fu R x - fu R y| ≤ C * ‖x-y‖ := by
  simpa only [fu,sub_apply,Real.norm_eq_abs,norm_eU,mul_one] using
    (dFast R x - dFast R y).le_of_opNorm_le (hR.d_lipschitz hl hx hy) eU

theorem Budget.fv_lipschitz (hx : x ∈ closedBall 0 b) (hy : y ∈ closedBall 0 b) :
    |fv R x - fv R y| ≤ C * ‖x-y‖ := by
  simpa only [fv,sub_apply,Real.norm_eq_abs,norm_eV,mul_one] using
    (dFast R x - dFast R y).le_of_opNorm_le (hR.d_lipschitz hl hx hy) eV

theorem Budget.fuu_lipschitz (hx : x ∈ closedBall 0 b) (hy : y ∈ closedBall 0 b) :
    |fuu R x - fuu R y| ≤ C * ‖x-y‖ := by
  have h := (d2Fast R x - d2Fast R y).le_of_opNorm_le (hR.d2_lipschitz hl hx hy) eU
  simpa only [fuu,sub_apply,Real.norm_eq_abs,norm_eU,mul_one] using
    ((d2Fast R x - d2Fast R y) eU).le_of_opNorm_le h eU

end FoldManifolds
