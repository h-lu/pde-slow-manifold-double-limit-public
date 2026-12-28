module
public import Solution.Passage.Prepared
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signs on the entire section box, including the outgoing side
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {A V a v d t : ℝ} {B f : ℝ → ℝ}

theorem hasDeriv_pos_right (hf : HasDerivAt f d t) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[>] t, f t < f s := by
  filter_upwards [self_mem_nhdsWithin,(hf.tendsto_slope.eventually (lt_mem_nhds hd)).filter_mono
    (nhdsWithin_mono _ (show Ioi t ⊆ {t}ᶜ from fun _ hx => (mem_Ioi.mp hx).ne'))] with s hs hh
  rw [slope_def_field] at hh
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr (show t < s from hs))).mp hh)

theorem hasDeriv_neg_left (hf : HasDerivAt f d t) (hd : d < 0) :
    ∀ᶠ s in 𝓝[<] t, f t < f s := by
  filter_upwards [self_mem_nhdsWithin,(hf.tendsto_slope.eventually (gt_mem_nhds hd)).filter_mono
    (nhdsWithin_mono _ (show Iio t ⊆ {t}ᶜ from fun _ hx => (mem_Iio.mp hx).ne))] with s hs hh
  rw [slope_def_field] at hh
  have h₀ := (div_lt_iff_of_neg (sub_neg.mpr (show s < t from hs))).mp hh
  rw [zero_mul] at h₀
  exact sub_pos.mp h₀

namespace ScalarSections
variable (h : ScalarSections p A V B)
include h

theorem horizontal_pos : 0 < A := h.sections.2.1.trans ((le_max_right _ _).trans_lt h.upper)

theorem vertical_pos : 0 < V := h.sections.1.trans h.vertical

theorem convex : StrictConvexOn ℝ (Icc (-A) A) B := by
  apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
  · exact fun _ ha => (h.graph _ ha).2.1.continuousAt.continuousWithinAt
  · intro a ha
    simpa only [iteratedDeriv_succ,iteratedDeriv_one,Function.iterate_succ,Function.iterate_zero,
      Function.comp_apply,id_eq] using! (h.graph a ha).2.2.1

theorem bottom (hr : Admissible p.R) : B 0 = 0 ∧ HasDerivAt B 0 0 := by
  have h₀ : (0:ℝ) ∈ Icc (-A) A := ⟨by linarith [h.horizontal_pos],h.horizontal_pos.le⟩
  have h₁ : (0:ℝ) ∈ Icc (-V) V := ⟨by linarith [h.vertical_pos],h.vertical_pos.le⟩
  have hd := ((h.graph _ h₀).2.1.differentiableAt (by norm_num)).hasDerivAt
  have he := (h.graph _ h₀).2.2.2 0 h₁
  have hb := (he.2.1.mp hr.zero).symm
  have hf : ContDiffAt ℝ ∞ p.R.f (0,B 0,0) := by rw [hb]; exact he.1
  have hz : dFast p.R (0,B 0,0) (1,deriv B 0,0) = 0 := by
    apply ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (f := fun a => (a,B a,(0:ℝ)))
      ((hasDerivAt_id _).prodMk (hd.prodMk (hasDerivAt_const _ _)))).unique
    refine (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr h.horizontal_pos) h.horizontal_pos] with a ha
    have hB := h.graph _ ha
    exact (hB.2.2.2 _ (abs_le.mp hB.1.le)).2.1.mpr rfl
  rw [hb,show ((0:ℝ),(0:ℝ),(0:ℝ)) = (0:BoxPoint) from rfl,
    show ((1:ℝ),deriv B 0,(0:ℝ)) = eU + deriv B 0 • eV by simp [eU,eV],
    map_add,map_smul] at hz
  change fu p.R 0 + deriv B 0 • fv p.R 0 = 0 at hz
  rw [hr.jets.1,hr.jets.2.1,smul_eq_mul] at hz
  exact ⟨hb,by rwa [show deriv B 0 = 0 by linarith] at hd⟩

theorem nonneg (hr : Admissible p.R) (ha : a ∈ Icc (-A) A) : 0 ≤ B a := by
  obtain ⟨hb,hd⟩ := h.bottom hr
  have hz : (0:ℝ) ∈ Icc (-A) A := ⟨by linarith [h.horizontal_pos],h.horizontal_pos.le⟩
  rcases lt_trichotomy a 0 with h'|h'|h'
  · have he := h.convex.slope_lt_of_hasDerivAt ha hz h' hd
    rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr h'),hb] at he
    linarith
  · rw [h',hb]
  · have he := h.convex.lt_slope_of_hasDerivAt hz ha h' hd
    rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr h'),hb] at he
    linarith

theorem below (ha : a ∈ Icc (-A) A) (hv : v ∈ Icc (-V) V) (hb : v < B a) :
    0 < p.R.f (a,v,0) := by
  have hz := h.graph a ha
  obtain ⟨hf,he,hd⟩ := hz.2.2.2 _ (abs_le.mp hz.1.le)
  have hp := hasDeriv_neg_left (hasDerivAt_fast_v hf) (hd rfl)
  obtain ⟨w,hw,hw'⟩ := (hp.and (show ∀ᶠ w in 𝓝[<] B a, w ∈ Ioo v (B a) from
    Ioo_mem_nhdsLT hb)).exists
  rw [he.mpr rfl] at hw
  by_contra! hn
  have hI : Icc v w ⊆ Icc (-V) V := Icc_subset_Icc hv.1 (hw'.2.le.trans (abs_le.mp hz.1.le).2)
  have hc : ContinuousOn (fun s => p.R.f (a,s,0)) (Icc v w) :=
    fun s hs => (hasDerivAt_fast_v (hz.2.2.2 _ (hI hs)).1).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hw'.1.le hc ⟨hn,hw.le⟩
  exact (hs.2.trans_lt hw'.2).ne ((hz.2.2.2 _ (hI hs)).2.1.mp hs')

end ScalarSections


end FoldManifolds
