module
public import Solution.Spectral.Maps
public import Solution.Tangent.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The derivative of a lifted chart and its exact range
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {f : Chart} {n : ℕ} {x : D} {K : ℝ} {V : Set D}

def timeCL : D →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ W ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).toContinuousLinearMap

def labelCL : D →L[ℝ] W :=
  ContinuousLinearMap.snd ℝ ℝ W ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).toContinuousLinearMap

def fastCL : E →L[ℝ] X :=
  ContinuousLinearMap.fst ℝ X X ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap

def slowCL : E →L[ℝ] X :=
  ContinuousLinearMap.snd ℝ X X ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap

def aMeanCL : E →L[ℝ] ℝ := coeffCL 0 ∘L fastCL
def bMeanCL : E →L[ℝ] ℝ := coeffCL 0 ∘L slowCL

def activeCL (n : ℕ) : D →L[ℝ] D :=
  parTime ∘L timeCL + parLabel ∘L clipCL n ∘L labelCL

def inactiveCL (n : ℕ) : Col :=
  ptSlow ∘L extLI.toContinuousLinearMap ∘L (labelCL - clipCL n ∘L labelCL)

@[simp] theorem active_apply (n : ℕ) (x : D) : activeCL n x = par x.fst (clip n x.snd) := by
  change par x.fst 0 + par 0 (clip n x.snd) = _
  rw [par_add, add_zero, zero_add]

@[simp] theorem inactive_apply (n : ℕ) (x : D) :
    inactiveCL n x = pt 0 (ext (x.snd - clip n x.snd)) := rfl

theorem lift_formula (n : ℕ) (f : Chart) : lift n f = base n f + ⇑(inactiveCL n) := rfl

theorem base_formula (n : ℕ) (f : Chart) : base n f = f ∘ activeCL n := by
  ext1 x
  rw [Function.comp_apply,active_apply]
  rfl

theorem active_fixed (hx : clip n x.snd = x.snd) : activeCL n x = x := by
  rw [active_apply,hx]
  rfl

theorem base_deriv_active (h : DifferentiableAt ℝ (base n f) x)
    (hx : clip n x.snd = x.snd) (v : D) :
    fderiv ℝ (base n f) x (activeCL n v) = fderiv ℝ (base n f) x v := by
  have hd : HasFDerivAt (base n f) (fderiv ℝ (base n f) x) (activeCL n x) := by
    rw [active_fixed hx]
    exact h.hasFDerivAt
  have he : base n f ∘ activeCL n = base n f := by
    funext y
    simp [base]
  have hh := hd.comp x (activeCL n).hasFDerivAt
  rw [he] at hh
  exact DFunLike.congr_fun hh.fderiv.symm v

theorem base_diff_of_lift (h : DifferentiableAt ℝ (lift n f) x) :
    DifferentiableAt ℝ (base n f) x := by
  rw [lift_formula] at h
  simpa using h.sub (inactiveCL n).differentiableAt

theorem lift_deriv (h : DifferentiableAt ℝ (base n f) x) :
    fderiv ℝ (lift n f) x = fderiv ℝ (base n f) x + inactiveCL n :=
  (h.hasFDerivAt.add (inactiveCL n).hasFDerivAt).fderiv

theorem adjoined_of_split (h : DifferentiableAt ℝ (lift n f) x)
    (hs : Split (fderiv ℝ (lift n f) x)) (hx : clip n x.snd = x.snd) : Adjoined n f x := by
  refine ⟨hs,?_⟩
  have hb := base_diff_of_lift h
  rw [lift_deriv hb]
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,v.snd - clip n v.snd,clip_orth n _, rfl⟩
  · rintro ⟨v,w,hw,rfl⟩
    let u := par (v.fst) (clip n v.snd + w)
    have hc : clip n u.snd = clip n v.snd := by
      rw [show u.snd = _ from par_snd _ _,clip_add,clip_idem,hw,add_zero]
    have hu : activeCL n u = activeCL n v := by rw [active_apply,active_apply,hc]; rfl
    refine ⟨u,?_⟩
    rw [add_apply,← base_deriv_active hb hx u,hu,base_deriv_active hb hx,
      inactive_apply,hc,show u.snd = _ from par_snd _ _,add_sub_cancel_left]

theorem Controlled.adjoined (h : Controlled K (lift n f) V) (hv : x ∈ V)
    (hx : clip n x.snd = x.snd) : Adjoined n f x :=
  adjoined_of_split ((h.2 x hv).1.differentiableAt one_ne_zero) (h.2 x hv).2.1 hx


end FoldManifolds
