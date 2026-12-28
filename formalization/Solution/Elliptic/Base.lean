module
public import Solution.Elliptic.Ranks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Fourier multipliers of the prescribed entrance tangent at the homogeneous point
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

theorem Sections.root_linear (hs : Sections p) (hh : 1/2 < p.h) (hL : 0 < p.L) (z : E) :
    fderiv ℝ (rootLoad p) (rootState p) z = qb p • z.snd := by
  have ha := algebraBound p hh hL
  obtain ⟨A,V,L,b,h⟩ := hs.sectionBox
  obtain ⟨A',ha₀,ha'⟩ := exists_between ((le_max_left _ _).trans_lt h.upper)
  obtain ⟨V',hv₀,hv'⟩ := exists_between h.vertical
  obtain ⟨R,he⟩ := h.extend ((abs_nonneg _).trans_lt ha₀) ha' (hs.1.trans hv₀) hv'
  have hd := (composeX_global hh hL ha he.fast 0 (rootState p)).2
  have heq : composeX p p.R.f 0 =ᶠ[𝓝 (rootState p)] composeX p R.f 0 := by
    filter_upwards [rootState_near hh hL ha hs.1 ha₀ hv₀] with x hx
    exact congrArg pack (he.modes hx).1
  have hp := h.original (ha₀.trans ha').le (by rw [abs_of_pos hs.1]; exact (hv₀.trans hv').le)
  obtain ⟨hu,hv⟩ := h.partials he ha₀ (by rw [abs_of_pos hs.1]; exact hv₀) ha'.le hv'.le
  have h₁ : partialScalar R.f eU (ub p,p.b,0) = pb p :=
    hu.trans (hasDerivAt_fast_u hp.1).deriv.symm
  have h₂ : partialScalar R.f eV (ub p,p.b,0) = qb p :=
    hv.trans (hasDerivAt_fast_v hp.1).deriv.symm
  have hg : HasFDerivAt (rootLoad p) (compositionD hh hL R.f 0 (rootState p) - pb p • fastCL)
      (rootState p) := (hd.congr_of_eventuallyEq heq).sub (pb p • fastCL).hasFDerivAt
  rw [hg.fderiv,sub_apply,rootState,compositionD_flat hh hL,h₁,h₂]
  exact add_sub_cancel_left _ _

theorem RootDomain.base_multiplier (h : RootDomain p δ)
    (hg : EntranceData p n k) (z : W) (j : ℕ) :
    fderiv ℝ (baseLift p n k) 0 z j = qb p / (μ p j - pb p) * ext (clip n z) j := by
  have h₀ : ‖(0:W)‖ < 2*p.r := by rw [norm_zero]; linarith [h.radius]
  have hi := h.linear_row hg h₀ z j
  have he : pairLift p n k 0 = rootState p := by
    simp only [pairLift,Function.comp_apply,clip_zero,basePair,hg.zero,atBase_zero,rootState]
  rw [pairLift_derivative hg h₀ z,he,h.sections.root_linear h.order h.length,pt_snd,
    show P n (qb p • ext (clip n z)) = qb p • P n (ext (clip n z)) from
      (projectionCL n).map_smul _ _,← ext_clip,clip_idem,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul] at hi
  have hp := sub_pos.mpr (h.sections.2.2.2.2.1.trans_le (μ_nonneg p j))
  rw [div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm]
  exact hi

theorem translated_zero (hg : EntranceData p n k) (e : ℝ) :
    translated p k e 0 = pt (flat (ai p e)) (flat p.b) := by
  rw [translated,atBase_zero,hg.base,show flat (ai p e - ub p) =
    flat (ai p e) - flat (ub p) from flatLI.map_sub _ _,add_sub_cancel]

theorem translated_lift_derivative (hg : EntranceData p n k) (e : ℝ)
    (hw : ‖w‖ < 2*p.r) (z : W) :
    fderiv ℝ (translated p k e ∘ clip n) w z =
      pt (fderiv ℝ (baseLift p n k) w z) (ext (clip n z)) :=
  pt_fderiv (((baseLift_smooth hg hw).differentiableAt one_ne_zero).hasFDerivAt.add_const
      (flat (ai p e - ub p)))
    ((extLI.toContinuousLinearMap.hasFDerivAt.comp w (clipCL n).hasFDerivAt).const_add (flat p.b)) z

end FoldManifolds

