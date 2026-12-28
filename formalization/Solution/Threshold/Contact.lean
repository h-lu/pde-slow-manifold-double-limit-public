module
public import Solution.Threshold.Fold
public import Solution.Threshold.Flat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced heat flow and strict increase of the maximal age
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {S : Family} {d : Bounds} {n : ℕ} {k : Critical}
  {R a t C : ℝ} {w : W}

theorem FlatPair.feedback_zero (hf : FlatPair p.R) (u v : ℝ) : p.R.g (u,v,0) = 0 := by
  obtain ⟨_,ν,_,hv,hg⟩ := hf
  have he : ν 0 = 0 := by simpa only [iteratedDeriv_zero] using hv 0
  rw [hg,he,zero_mul]

theorem FlatPair.feedback_mode (hf : FlatPair p.R) (y : E) (j : ℕ) :
    mode p p.R.g 0 y j = 0 := by
  simp [mode,atField,hf.feedback_zero]

theorem FlatPair.slow_nonconstant (hf : FlatPair p.R) (y : E) (n j : ℕ) (hj : 0 < j) :
    slow p n 0 y j = 0 := by
  simp [slow,hj.ne',hf.feedback_mode]

theorem Reduced.heat_formula (h : Reduced p n d k w) (hf : FlatPair p.R)
    (ht : t ∈ Icc 0 (k.T w)) (j : ℕ) :
    tail (k.red w t) j = Real.exp (-μ p (j+1)*t)*w j := by
  obtain ⟨_,_,hv,_,_,_,_,_,H,_,hH,he⟩ := h
  have hr := he (j+1) t ht
  have hz : EqOn (fun r => Real.exp (-μ p (j+1)*(t-r)) * H r (j+1))
      (fun _ => 0) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    intro r hr'
    have ht' : r ∈ Icc 0 (k.T w) := ⟨hr'.1,hr'.2.trans ht.2⟩
    dsimp only
    rw [(hH r ht').2.2.2,hf.slow_nonconstant _ _ _ (Nat.succ_pos _),mul_zero]
  dsimp only at hr
  rw [intervalIntegral.integral_congr hz,intervalIntegral.integral_zero,hv] at hr
  simpa [atBase,vOf] using hr

theorem Reduced.first_mode (h : Reduced p n d k (a • axis 0)) (hf : FlatPair p.R)
    (ht : t ∈ Icc 0 (k.T (a • axis 0))) :
    tail (k.red (a • axis 0) t) = (Real.exp (-μ p 1*t)*a) • axis 0 := by
  apply eq_of_coords
  intro j
  rw [h.heat_formula hf ht]
  cases j <;> simp

theorem Reduced.contact_identity (h : Reduced p n d k w) (hb : 0 < p.b) :
    p.b - k.T w = bf k (tail (contact k w)) := by
  have hT : 0 < k.T w := (half_pos hb).trans h.1
  obtain ⟨_,_,_,_,_,he,_,_,_,_,ht,_⟩ := h
  rw [← (ht _ (right_mem_Icc.mpr hT.le)).2.2.1]
  exact sub_eq_zero.mp he

theorem SectionCore.reduced_bdd (h : SectionCore p C S) (hr : 0 < p.r)
    (hR : R ≤ p.r/4) :
    BddAbove ((S.crit pde).T '' closedBall 0 R) := by
  obtain ⟨d,Y,_,_,hs⟩ := h.2.2.2.2.2
  refine ⟨2*p.b,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  have hw' : w ∈ ballN pde p.r :=
    ⟨clip_pde _,(mem_closedBall_zero_iff.mp hw).trans_lt (by linarith)⟩
  exact ((hs pde).2 _ hw').1.2.1.le

/-- The point realizing a strict increase can be chosen strictly inside
any admissible physical ball. The proof uses the actual first contact. -/
theorem SectionCore.older_point (h : SectionCore p C S) (hh : 1/2 < p.h) (hπ : p.L = Real.pi)
    (hf : FlatPair p.R) (hb : 0 < p.b) (hR : R ∈ Ioc 0 (p.r/4)) :
    ∃ a : ℝ, a ∈ Ioo 0 R ∧ p.b < (S.crit pde).T (a • axis 0) := by
  obtain ⟨d,Y,_,_,hs⟩ := h.2.2.2.2.2
  have hr : 0 < p.r := by linarith [hR.1,hR.2]
  obtain ⟨r,hr',hneg⟩ := (hs pde).1.fold_negative hh hπ hf.1 hr
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hR.1 hr')
  obtain ⟨haR,har⟩ := lt_min_iff.mp ha'
  have hw : a • axis 0 ∈ ballN pde p.r := by
    refine ⟨clip_pde _,?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,norm_axis,mul_one]
    linarith [hR.2]
  have hred := ((hs pde).2 _ hw).1
  let t := (S.crit pde).T (a • axis 0)
  have ht : 0 < t := (half_pos hb).trans hred.1
  have he := hred.contact_identity hb
  unfold contact at he
  rw [hred.first_mode hf (right_mem_Icc.mpr ht.le)] at he
  have he' : Real.exp (-μ p 1 * t) * a ≤ r := by
    have h₀ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (μ_nonneg p 1)) ht.le
    exact (mul_le_of_le_one_left ha.le (Real.exp_le_one_iff.mpr h₀)).trans har.le
  exact ⟨a,⟨ha,haR⟩,sub_neg.mp (he.trans_lt (hneg _ (mul_pos (Real.exp_pos _) ha) he'))⟩

theorem SectionCore.theta_strict (h : SectionCore p C S) (hh : 1/2 < p.h) (hπ : p.L = Real.pi)
    (hf : FlatPair p.R) (hb : 0 < p.b) (hR : R ∈ Ioc 0 (p.r/4)) :
    p.b < theta S R := by
  obtain ⟨a,ha,ht⟩ := h.older_point hh hπ hf hb hR
  have hr : 0 < p.r := by linarith [hR.1,hR.2]
  have hw : a • axis 0 ∈ closedBall (0:W) R := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos ha.1,norm_axis,mul_one]
    exact ha.2.le
  exact ht.trans_le (le_csSup (h.reduced_bdd hr hR.2) (mem_image_of_mem _ hw))
theorem Reduced.heat_contraction (h : Reduced p n d k w) (hf : FlatPair p.R)
    (ht : t ∈ Icc 0 (k.T w)) : ‖tail (k.red w t)‖ ≤ ‖w‖ := by
  refine norm_le_of_coords fun j => ?_
  rw [h.heat_formula hf ht,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (μ_nonneg _ _)) ht.1))

theorem SectionCore.flat_ages (h : SectionCore p C S) (hh : 1/2 < p.h) (hπ : p.L = Real.pi)
    (hf : FlatPair p.R) (hb : 0 < p.b) :
    ∃ D₀ > 0, ∀ R ∈ Ioc 0 (p.r/4), p.b < theta S R ∧ theta S R ≤ p.b + D₀*R^2 := by
  have hs : ∀ R ∈ Ioc 0 (p.r/4), p.b < theta S R := fun _ => h.theta_strict hh hπ hf hb
  obtain ⟨d,Y,_,_,hd⟩ := h.2.2.2.2.2
  have hc := (hd pde).1.2.1
  refine ⟨d.C,hc,fun R hR => ⟨hs R hR,?_⟩⟩
  refine csSup_le ((show (closedBall (0:W) R).Nonempty from
    ⟨0,mem_closedBall_self hR.1.le⟩).image _) ?_
  rintro _ ⟨w,hw,rfl⟩
  have hw' := mem_closedBall_zero_iff.mp hw
  have hw₀ : w ∈ ballN pde p.r := ⟨clip_pde _,by linarith [hR.1,hR.2]⟩
  have hr := ((hd pde).2 _ hw₀).1
  have ht := right_mem_Icc.mpr ((half_pos hb).trans hr.1).le
  have h₁ := (hr.heat_contraction hf ht).trans hw'
  have h₂ := (hr.in_branch ht).1.tail (hr.in_branch ht).2
  have he := ((hd pde).1.2.2.2.2.2.2.2.1 _ h₂).2.1
  have he' := hr.contact_identity hb
  unfold contact at he'
  linarith [neg_le_abs (bf (S.crit pde) (tail ((S.crit pde).red w ((S.crit pde).T w)))),
    abs_nonneg ((S.crit pde).af (tail ((S.crit pde).red w ((S.crit pde).T w)))),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) hc.le]

end FoldManifolds
