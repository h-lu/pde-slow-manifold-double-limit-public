module
public import Solution.Passage.Left
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform scalar passage through a larger exit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {A V c e η l D r R H : ℝ} {L K : NNReal}

structure PreparedPassage (p : Data) (e l C r R : ℝ) (y : ℝ → ℝ) (u t : ℝ) : Prop where
  prepared : Homogeneous p e C l u y
  larger : t ∈ Ioo u (horizon p e)
  hit : First y 0 t r
  early : t ≤ testEnd p e
  range : ∀ s ∈ Icc l t, |y s| < R ∧
    HasDerivAt y (p.R.f (y s,clock p e s,e)) s ∧ e/C ≤ deriv y s

structure Preparation (p : Data) (c η e D R : ℝ) (L K : NNReal) : Prop where
  small : e ∈ Ioc 0 η
  unit : e ≤ 1
  root : ∃! u, entryRoot p e u
  close : |ai p e - ub p| ≤ D*e
  inside : |ub p| + D*e + L*e^2 < R
  short : K*(L+1)*e ≤ baseSlope p-c

theorem ScalarControl.through (h : ScalarControl p A V c η L K)
    (hg : Preparation p c η e D R L K) (hl : l ∈ Icc (-(e^2)) 0)
    (hv : p.b + e ≤ V) (hu : 2*A*e < c*p.b/2)
    (hr : p.ρ < r) (hr' : r < R) (hR : R ≤ A) :
    ∃ y u t, PreparedPassage p e l (max D c⁻¹) r R y u t := by
  have hp := hg.small.1
  have hc := h.slope.1
  have hs : -1 ≤ l := by nlinarith [hg.unit,hl.1]
  obtain ⟨y,hy,ho⟩ := h.solve ⟨by linarith [h.small],hg.small.2⟩ hl.2
    (testEnd_mem h.sections.1 hp).1.le (ai p e)
  have hY : BlockOrbit p A V e l y := ⟨⟨hs,hl.2⟩,hy,ho⟩
  have hb : entryRoot p e (y 0) := hy.symm ▸ (Classical.epsilon_spec hg.root.exists :
    entryRoot p e (ai p e))
  have hm : |y 0| + L*e^2 < R := by
    rw [hy]
    linarith [abs_sub_abs_le_abs_sub (ai p e) (ub p),hg.inside,hg.close]
  have ha := (le_add_of_nonneg_right (show 0 ≤ (L:ℝ)*e^2 by positivity)).trans_lt hm
  obtain ⟨t,ht,hf,ht',hh⟩ := h.forward hg.small hY (ha.trans_le hR) hb hu
    (show r ∈ Ioo 0 A from ⟨h.sections.2.1.trans hr,hr'.trans_le hR⟩)
  have hi : ContinuousOn y (Icc 0 t) :=
    fun s hst => (hh s hst).2.2.1.continuousAt.continuousWithinAt
  obtain ⟨u,hut,hu'⟩ := exists_first hi ((entryRoot_neg h.sections.1 hb).trans h.sections.2.1)
    (hr.le.trans_eq hf.2.1.symm) ht.1.le
  have hot : u < t := hut.2.lt_of_ne (fun he => hr.ne (hu'.2.1.symm.trans
    ((congrArg y he).trans hf.2.1)))
  have hd : e / max D c⁻¹ ≤ e*c := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hp.le
    simpa only [one_div,inv_inv] using
      one_div_le_one_div_of_le (inv_pos.mpr hc) (le_max_right D c⁻¹)
  have hw (s : ℝ) (hst : s ∈ Icc l t) :
      |y s| < R ∧ HasDerivAt y (p.R.f (y s,clock p e s,e)) s ∧ e/max D c⁻¹ ≤ deriv y s := by
    rcases le_total s 0 with he|he
    · obtain ⟨ha',ho',hd'⟩ := h.left hg.small hg.unit hv hY hm hR hb hg.short hl.1 ⟨hst.1,he⟩
      exact ⟨ha',ho',hd.trans hd'⟩
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hh _ ⟨he,hst.2⟩
      exact ⟨abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le h₁,h₂.trans_lt hr'⟩,h₃,hd.trans h₄⟩
  exact ⟨y,u,t,⟨hg.root,hg.close.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le),
    hy,hu',hut.1,hot.trans ht.2,fun _ ht' => (hw _ (Icc_subset_Icc_right hot.le ht')).2⟩,
    ⟨hot,ht.2⟩,hf,ht',hw⟩


end FoldManifolds
