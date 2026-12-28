module
public import Solution.Passage.Increasing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar first hit strictly before the prescribed horizon
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {A V c e η l t u r : ℝ} {L K : NNReal} {y : ℝ → ℝ}

theorem testEnd_mem (hb : 0 < p.b) (he : 0 < e) :
    testEnd p e ∈ Ioo 0 (horizon p e) := by
  unfold testEnd horizon
  exact ⟨by positivity,by field_simp; linarith⟩

theorem entryRoot_neg (hb : 0 < p.b) (hr : entryRoot p e r) : r < 0 :=
  hr.1.2.trans (by have := Real.sqrt_pos.mpr hb; linarith)

theorem ScalarControl.exit (h : ScalarControl p A V c η L K) (he : e ∈ Ioc 0 η)
    (hy : BlockOrbit p A V e l y) (ha : |y 0| < A) (hr : entryRoot p e (y 0))
    (hu : 2*A*e < c*p.b/2) (hr' : r ∈ Ioo 0 A) :
    ∃ t ∈ Ioc 0 (testEnd p e), First y 0 t r := by
  have hb := h.sections.1
  have hp := he.1
  have h₀ := (entryRoot_neg hb hr).trans hr'.1
  have ht := (testEnd_mem hb hp).1
  have hc := hy.cont.mono (Icc_subset_Icc_left (b := testEnd p e) hy.left.2)
  by_cases hf : ∃ t ∈ Icc 0 (testEnd p e), r ≤ y t
  · obtain ⟨t,ht,hf⟩ := hf
    obtain ⟨u,hu',hi⟩ := exists_first (hc.mono (Icc_subset_Icc_right ht.2)) h₀ hf ht.1
    exact ⟨u,⟨hu'.1,hu'.2.trans ht.2⟩,hi⟩
  push Not at hf
  have hA := h.increasing he hy ha hr le_rfl (fun t ht => (hf t ht).trans hr'.2)
  let s := 3*p.b/(2*e)
  have hs : 0 < s := by unfold s; positivity
  have hst : s < testEnd p e := by unfold s testEnd; field_simp; linarith
  have hJ := Icc_subset_Icc_left (b := testEnd p e) hs.le
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope y (blockSpeed p A V e y) hst (hc.mono hJ)
    (fun t ht => hy.ode t ⟨hy.left.2.trans (hs.trans ht.1).le,ht.2.le⟩)
  have h₁ := hJ (Ioo_subset_Icc_self hv)
  have h₂ := abs_lt.mp ha
  have hm : y v ∈ Icc (-A) A :=
    ⟨h₂.1.le.trans (hA v h₁).1,(hf v h₁).le.trans hr'.2.le⟩
  have hn := abs_le.mp ((clock_on_test hb hp h₁).trans h.vertical.le)
  have h₃ : clock p e v ≤ -p.b/2 := by
    have hx := (div_lt_iff₀ (by positivity : 0 < 2*e)).mp hv.1
    unfold clock
    linarith
  have h₄ := (h.test e ⟨by linarith [h.small],he.2⟩ _ hm _ hn).2.2 h₃
  rw [blockSpeed,blockForce,truncateAt_eq hm,truncateAt_eq hn] at hv'
  rw [hv',lt_div_iff₀ (sub_pos.mpr hst)] at h₄
  have h₅ : 2*A < c*(testEnd p e-s) := by
    apply (mul_lt_mul_iff_left₀ hp).mp
    convert hu using 1
    unfold testEnd s
    field_simp
    ring
  linarith [(hA s ⟨hs.le,hst.le⟩).1,hf _ (right_mem_Icc.mpr ht.le),hr'.2]

theorem ScalarControl.forward (h : ScalarControl p A V c η L K) (he : e ∈ Ioc 0 η)
    (hy : BlockOrbit p A V e l y) (ha : |y 0| < A) (hr : entryRoot p e (y 0))
    (hu : 2*A*e < c*p.b/2) (hr' : r ∈ Ioo 0 A) :
    ∃ u ∈ Ioo 0 (horizon p e), First y 0 u r ∧ u ≤ testEnd p e ∧
      ∀ t ∈ Icc 0 u, y 0 ≤ y t ∧ y t ≤ r ∧
        HasDerivAt y (p.R.f (y t,clock p e t,e)) t ∧ e*c ≤ deriv y t := by
  obtain ⟨u,ht,hf⟩ := h.exit he hy ha hr hu hr'
  have hb (t : ℝ) (htt : t ∈ Icc 0 u) : y t ≤ r := by
    rcases htt.2.eq_or_lt with hh|hh
    · exact hh.symm ▸ hf.2.1.le
    · exact (hf.2.2 _ ⟨htt.1,hh⟩).le
  have hs := h.increasing he hy ha hr ht.2 (fun t htt => (hb t htt).trans_lt hr'.2)
  refine ⟨u,⟨ht.1,ht.2.trans_lt (testEnd_mem h.sections.1 he.1).2⟩,hf,ht.2,fun t htt => ?_⟩
  have hh : t ∈ Icc 0 (testEnd p e) := ⟨htt.1,htt.2.trans ht.2⟩
  have hy' : t ∈ Icc l (testEnd p e) := ⟨hy.left.2.trans htt.1,hh.2⟩
  have hu' := hs t htt
  exact ⟨hu'.1,hb _ htt,hy.restore hy' (abs_le.mpr ⟨(abs_lt.mp ha).1.le.trans hu'.1,
    (hb _ htt).trans hr'.2.le⟩) ((clock_on_test h.sections.1 he.1 hh).trans h.vertical.le),
    hu'.2.trans_eq (hy.ode _ hy').deriv.symm⟩


end FoldManifolds
