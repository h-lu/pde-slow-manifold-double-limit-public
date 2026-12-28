module
public import Solution.Scalar.Entry
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The entire scalar zero graph and its strict curvature
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

theorem real_map_invertible (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext_ring
    simp [h]
  · apply ContinuousLinearMap.ext_ring
    simp [h]

/-- A choice on the full vertical interval, subsequently identified with the
local implicit functions on overlapping neighborhoods. -/
def scalarZero (R : Reaction) (A u : ℝ) :=
  Classical.epsilon (fun v => |v| < A ∧ R.f (u,v,0) = 0)

variable {R : Reaction} {b C A a v : ℝ} {l : ℕ}

theorem local_zero {A : ℝ} (hf : ContDiffAt ℝ ∞ R.f (a,v,0)) (hfv : fv R (a,v,0) < 0)
    (hz : R.f (a,v,0) = 0) (hv : |v| < A) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g a ∧ ∀ᶠ x in 𝓝 a, |g x| < A ∧ R.f (x,g x,0) = 0 := by
  let f := fun x : ℝ × ℝ => R.f (x.1,x.2,0)
  have hc : ContDiffAt ℝ ∞ f (a,v) :=
    hf.comp (a,v) (f := fun x : ℝ × ℝ => (x.1,x.2,(0:ℝ))) (by fun_prop)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ f (a,v) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have h₁ := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt v (f := fun t => (a,t))
      ((hasDerivAt_const v a).prodMk (hasDerivAt_id v))
    have h₂ : fderiv ℝ f (a,v) (0,1) = fv R (a,v,0) := h₁.unique (hasDerivAt_fast_v hf)
    exact real_map_invertible _ (show fderiv ℝ f (a,v) (0,1) ≠ 0 from (h₂.trans_lt hfv).ne)
  let g := hc.implicitFunction hn hi
  have hcd : ContDiffAt ℝ ∞ g a := hc.contDiffAt_implicitFunction hn hi
  have he : g a = v := hc.implicitFunction_apply_self hn hi
  have he' : ∀ᶠ x in 𝓝 a, f (x,g x) = f (a,v) := hc.eventually_apply_implicitFunction hn hi
  refine ⟨g,hcd,?_⟩
  have ha := hcd.continuousAt.abs.eventually_lt continuousAt_const
    (show |g a| < A by rw [he]; exact hv)
  exact (ha.and he').mono fun _ ht => ⟨ht.1,ht.2.trans hz⟩

namespace ScalarBox
variable (h : ScalarBox R b C A l)
include h

theorem scalarZero_spec (ha : |a| ≤ A) :
    |scalarZero R A a| < A ∧ R.f (a,scalarZero R A a,0) = 0 ∧
      ∀ v, |v| ≤ A → (R.f (a,v,0) = 0 ↔ v = scalarZero R A a) := by
  obtain ⟨z,hz,hf,hu⟩ := h.vertical_root ha
  have hm : |scalarZero R A a| < A ∧ R.f (a,scalarZero R A a,0) = 0 :=
    Classical.epsilon_spec (show ∃ v, |v| < A ∧ R.f (a,v,0) = 0 from ⟨z,hz,hf⟩)
  rw [(hu _ hm.1.le).mp hm.2]
  exact ⟨hz,hf,hu⟩

theorem scalarZero_smooth (ha : |a| < A) :
    ContDiffAt ℝ ∞ (scalarZero R A) a := by
  obtain ⟨hz,hf,_⟩ := h.scalarZero_spec ha.le
  have hx : ‖(a,scalarZero R A a,(0:ℝ))‖ ≤ A :=
    (box_norm _ _ _ _).mpr ⟨ha.le,hz.le,by simp [h.pos.le]⟩
  obtain ⟨g,hg,he⟩ := local_zero (h.smooth hx).1 ((h.Fv hx).2.trans_lt (by norm_num)) hf hz
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [he, isOpen_Ioo.mem_nhds (abs_lt.mp ha)] with u hu hu'
  exact ((h.scalarZero_spec (abs_lt.mpr hu').le).2.2 _ hu.1.le).mp hu.2 |>.symm

theorem tangent_zero (ha : |a| < A) :
    dFast R (a,scalarZero R A a,0) (1,deriv (scalarZero R A) a,0) = 0 := by
  let g := scalarZero R A
  have hg := ((h.scalarZero_smooth ha).differentiableAt (by simp)).hasDerivAt
  have hx : ‖(a,g a,(0:ℝ))‖ ≤ A := (box_norm _ _ _ _).mpr
    ⟨ha.le,(h.scalarZero_spec ha.le).1.le,by simp [h.pos.le]⟩
  have hd := ((h.smooth hx).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a
    (f := fun t => (t,g t,(0:ℝ))) ((hasDerivAt_id a).prodMk (hg.prodMk (hasDerivAt_const a 0)))
  apply hd.unique
  refine (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ha)] with u hu
  exact (h.scalarZero_spec (abs_lt.mpr hu).le).2.1

theorem curvature_eq (ha : |a| < A) :
    let g := scalarZero R A
    let x : BoxPoint := (a,g a,0)
    let t : BoxPoint := (1,deriv g a,0)
    d2Fast R x t t + iteratedDeriv 2 g a * fv R x = 0 := by
  let g := scalarZero R A
  let x := fun u => (u,g u,(0:ℝ))
  let t := fun u => ((1:ℝ),deriv g u,(0:ℝ))
  have hg := h.scalarZero_smooth ha
  have h₁ := (hg.differentiableAt (by simp)).hasDerivAt
  have h₂ := ((hg.derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hx : ‖x a‖ ≤ A := (box_norm _ _ _ _).mpr
    ⟨ha.le,(h.scalarZero_spec ha.le).1.le,by simp [h.pos.le]⟩
  have hc := ((smooth_dFast (h.smooth hx).1).differentiableAt (by simp)).hasFDerivAt
  have ht : HasDerivAt t (0,deriv (deriv g) a,0) a :=
    (hasDerivAt_const a 1).prodMk (h₂.prodMk (hasDerivAt_const a 0))
  have hd := (hc.comp_hasDerivAt a (f := x)
    ((hasDerivAt_id a).prodMk (h₁.prodMk (hasDerivAt_const a 0)))).clm_apply ht
  have he : (0,deriv (deriv g) a,(0:ℝ)) = deriv (deriv g) a • eV := by
    simp [eV, Prod.smul_mk]
  have hh : HasDerivAt (fun u => dFast R (x u) (t u)) 0 a := by
    refine (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ha)] with u hu
    exact h.tangent_zero (abs_lt.mpr hu)
  have he' := hd.unique hh
  rw [he, map_smul, smul_eq_mul] at he'
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using! he'

theorem slope_bound (ha : |a| < A) : |deriv (scalarZero R A) a| ≤ 2*(C*A) := by
  let m := deriv (scalarZero R A) a
  let x : BoxPoint := (a,scalarZero R A a,0)
  have hx : ‖x‖ ≤ A := (box_norm _ _ _ _).mpr
    ⟨ha.le,(h.scalarZero_spec ha.le).1.le,by simp [h.pos.le]⟩
  have he : dFast R x (1,m,0) = 0 := h.tangent_zero ha
  have ht : ((1:ℝ),m,(0:ℝ)) = eU + m • eV := by simp [eU,eV,Prod.smul_mk]
  rw [ht, map_add, map_smul, smul_eq_mul] at he
  have h₀ : m * fv R x = -fu R x := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
  have h₁ : 3/4 ≤ |fv R x| := by linarith [(h.Fv hx).2,neg_le_abs (fv R x)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg m)
  rw [← abs_mul, h₀, abs_neg] at h₂
  change |m| ≤ _
  linarith [h.Fu hx,abs_nonneg m]

theorem curvature_pos (ha : |a| < A) : 0 < iteratedDeriv 2 (scalarZero R A) a := by
  let g := scalarZero R A
  let m := deriv g a
  let x : BoxPoint := (a,g a,0)
  let t : BoxPoint := (1,m,0)
  let H := d2Fast R x
  have hx : ‖x‖ ≤ A := (box_norm _ _ _ _).mpr
    ⟨ha.le,(h.scalarZero_spec ha.le).1.le,by simp [h.pos.le]⟩
  have hm : |m| ≤ 2*(C*A) := h.slope_bound ha
  have ht : ‖t‖ ≤ 1 :=
    (box_norm _ _ _ _).mpr ⟨by simp,by linarith [h.size.first],by norm_num⟩
  have hs : ‖t-eU‖ = |m| := by simp [t,eU]
  have hH : ‖H‖ ≤ C := h.budget.d2_bound h.order
    (mem_closedBall_zero_iff.mpr (hx.trans h.size.fits))
  have h₁ : ‖H (t-eU) t‖ ≤ C*|m| := by
    refine ((H (t-eU)).le_opNorm t).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_
    rw [← hs]
    exact H.le_of_opNorm_le hH _
  have h₂ : ‖H eU (t-eU)‖ ≤ C*|m| := by
    rw [← hs]
    exact (H eU).le_of_opNorm_le (by simpa using H.le_of_opNorm_le hH eU) _
  have h₃ : C*|m| < 1/4 := by
    linarith [mul_le_mul_of_nonneg_left hm h.cost_pos.le,h.size.second]
  rw [map_sub, sub_apply, Real.norm_eq_abs, abs_le] at h₁
  rw [map_sub, Real.norm_eq_abs, abs_le] at h₂
  have h₄ : 3/2 ≤ H eU eU := (h.Fuu hx).1
  have h₅ : H t t + iteratedDeriv 2 g a * fv R x = 0 := h.curvature_eq ha
  by_contra! hn
  have h₆ : 0 ≤ iteratedDeriv 2 g a * fv R x := mul_nonneg_of_nonpos_of_nonpos hn
    ((h.Fv hx).2.trans (by norm_num))
  linarith

end ScalarBox

end FoldManifolds

