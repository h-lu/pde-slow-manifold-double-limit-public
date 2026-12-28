module
public import Solution.Threshold.Feedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The radius-squared estimate for maximal ages at fixed sections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {S : Family} {k : Critical} {d : Bounds} {K Y M t R : ℝ} {v : X} {w : W}

theorem Reduced.slow_growth (h : Reduced p pde d k w) (hM : 0 ≤ M)
    (hf : ∀ v, InBranch d k v → ∀ x : X,
      (∀ j, x j = slow p pde 0 (pt (U k v) v) j) → ‖Q x‖ ≤ M*‖tail v‖)
    (ht : t ∈ Icc 0 (k.T w)) :
    ‖tail (k.red w t)‖ ≤ Real.sqrt (Real.exp ((1+M^2)*(2*p.b))) * ‖w‖ := by
  obtain ⟨_,hT,h₀,hc,_,_,_,_,H,hH,hs,he⟩ := h
  have hf' (s) (hs' : s ∈ Icc 0 (k.T w)) : ‖Q (H s)‖ ≤ M*‖Q (k.red w s)‖ := by
    rw [← ext_tail (k.red w s),norm_ext]
    exact hf _ (hs _ hs').1 _ (hs _ hs').2.2.2
  have hp : HeatPath p (ext w) (M*d.Z) (k.T w) (Q ∘ k.red w) (Q ∘ H) := by
    refine ⟨by rw [Function.comp_apply,h₀,atBase,Q_vOf],
      removeCL.continuous.comp_continuousOn hc,removeCL.continuous.comp_continuousOn hH,
      fun s hs' => ?_,fun s _ => by simp [Q_apply],fun j => ?_⟩
    · exact (hf _ (hs _ hs').1 _ (hs _ hs').2.2.2).trans
        (mul_le_mul_of_nonneg_left (hs _ hs').1.2.1.le hM)
    · by_cases hj : j = 0
      · subst j; simp [Heat,Q_apply]
      · simpa only [Function.comp_apply,Q_apply,ite_eq_right hj] using he j
  have hi := hp.energy_growth hf' ht
  rw [Function.comp_apply,← ext_tail,norm_ext,norm_ext] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hT.le (by positivity)))) (norm_nonneg _))

theorem SectionCore.ages (hc : SectionCore p K S) (hs : Sections p)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K) (hr : 0 < p.r) :
    ∃ D > 0, ∀ w ∈ ballN pde p.r, |(S.crit pde).T w - p.b| ≤ D*‖w‖^2 := by
  obtain ⟨d,Y,hY,hf,hg⟩ := hc.2.2.2.2.2
  obtain ⟨M,hM,hi⟩ := (hg pde).1.slow_feedback hs hh hL ha hr hY hf
  have hd := (hg pde).1.2.1
  let L := Real.sqrt (Real.exp ((1+M^2)*(2*p.b)))
  have hl : 0 < L := Real.sqrt_pos.mpr (Real.exp_pos _)
  refine ⟨d.C * L^2,by positivity,fun w hw => ?_⟩
  have h := ((hg pde).2 _ hw).1
  have ht := right_mem_Icc.mpr ((half_pos hs.1).trans h.1).le
  have hb := h.slow_growth hM hi ht
  have hz := (h.in_branch ht).1.tail (h.in_branch ht).2
  have hq := ((hg pde).1.2.2.2.2.2.2.2.1 _ hz).2.1
  rw [abs_sub_comm,h.contact_identity hs.1,mul_assoc,← mul_pow]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hq.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hd.le))

theorem SectionCore.theta_quadratic (hc : SectionCore p K S) (hs : Sections p)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K) (hr : 0 < p.r) :
    ∃ D > 0, ∀ R ∈ Ioc 0 (p.r/4), p.b ≤ theta S R ∧ |theta S R - p.b| ≤ D*R^2 := by
  obtain ⟨D,hD,ht⟩ := hc.ages hs hh hL ha hr
  have h₀ : (S.crit pde).T 0 = p.b := by
    have he := ht 0 (zero_mem_ballN _ hr)
    simpa [sub_eq_zero] using he
  refine ⟨D,hD,fun R hR => ?_⟩
  have hw₀ := mem_closedBall_self (x := (0:W)) hR.1.le
  have hl : p.b ≤ theta S R := h₀.symm.trans_le
    (le_csSup (hc.reduced_bdd hr hR.2) (mem_image_of_mem _ hw₀))
  refine ⟨hl,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl),sub_le_iff_le_add]
  refine csSup_le ((show (closedBall (0:W) R).Nonempty from ⟨0,hw₀⟩).image _) ?_
  rintro _ ⟨w,hw,rfl⟩
  have hn := mem_closedBall_zero_iff.mp hw
  have hw' : w ∈ ballN pde p.r := ⟨clip_pde _,by linarith [hR.1,hR.2]⟩
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans ((ht w hw').trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hD.le)))

end FoldManifolds
