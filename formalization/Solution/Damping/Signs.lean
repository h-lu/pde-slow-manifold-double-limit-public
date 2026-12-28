module
public import Solution.Damping.Restore
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform signs on both sides of the strictly convex critical curve
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T h : ℝ} {f g : ℝ → ℝ}

theorem SectionBox.scalar (q : SectionBox p A V L B) : ScalarSections p A V B := by
  refine ⟨q.sections,q.upper,q.vertical,fun a ha => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := q.box a ha
  refine ⟨h₁,h₂,h₃,fun v hv => ?_⟩
  obtain ⟨h₅,_,_,h₆,h₇⟩ := h₄ v hv
  exact ⟨h₅,h₆,fun he => (hasDerivAt_fast_v h₅).deriv.symm.trans_lt (h₇ (.inl he))⟩

namespace ScalarSections
variable (q : ScalarSections p A V B)
include q

theorem above (ha : a ∈ Icc (-A) A) (hv : v ∈ Icc (-V) V) (hb : B a < v) :
    p.R.f (a,v,0) < 0 := by
  have hz := q.graph a ha
  obtain ⟨hf,he,hd⟩ := hz.2.2.2 _ (abs_le.mp hz.1.le)
  have hp := hasDeriv_pos_right (hasDerivAt_fast_v hf).neg (neg_pos.mpr (hd rfl))
  obtain ⟨w,hw,hw'⟩ := (hp.and (show ∀ᶠ w in 𝓝[>] B a, w ∈ Ioo (B a) v from
    Ioo_mem_nhdsGT hb)).exists
  simp only [Pi.neg_apply,neg_lt_neg_iff,he.mpr rfl] at hw
  by_contra! hn
  have hI : Icc w v ⊆ Icc (-V) V := Icc_subset_Icc ((abs_le.mp hz.1.le).1.trans hw'.1.le) hv.2
  have hc : ContinuousOn (fun s => p.R.f (a,s,0)) (Icc w v) :=
    fun s hs => (hasDerivAt_fast_v (hz.2.2.2 _ (hI hs)).1).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hw'.2.le hc ⟨hw.le,hn⟩
  exact (hw'.1.trans_le hs.1).ne' ((hz.2.2.2 _ (hI hs)).2.1.mp hs')

theorem left_root : B (ub p) = p.b := by
  have ha := abs_le.mp ((le_max_left _ _).trans q.upper.le)
  have hv : |p.b| ≤ V := by rw [abs_of_pos q.sections.1]; exact q.vertical.le
  exact (((q.graph _ ha).2.2.2 p.b (abs_le.mp hv)).2.1.mp q.sections.base.2).symm

theorem strict_left (hr : Admissible p.R) (ha : a ∈ Icc (-A) A) (ht : a < t) (ht' : t < 0) :
    B t < B a := by
  have hz : (0:ℝ) ∈ Icc (-A) A := ⟨by linarith [q.horizontal_pos],q.horizontal_pos.le⟩
  have hh := q.convex.slope_strict_mono_adjacent ha hz ht ht'
  have hn := q.nonneg hr ⟨ha.1.trans ht.le,ht'.le.trans q.horizontal_pos.le⟩
  rw [(q.bottom hr).1] at hh
  have hi := hh.trans_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (sub_nonneg.mpr ht'.le))
  rw [div_lt_iff₀ (sub_pos.mpr ht)] at hi
  linarith

theorem strict_right (hr : Admissible p.R) (ha : a ∈ Icc (-A) A) (ht : 0 < t) (ht' : t < a) :
    B t < B a := by
  have hz : (0:ℝ) ∈ Icc (-A) A := ⟨by linarith [q.horizontal_pos],q.horizontal_pos.le⟩
  have hh := q.convex.slope_strict_mono_adjacent hz ha ht ht'
  have hn := q.nonneg hr ⟨hz.1.trans ht.le,ht'.le.trans ha.2⟩
  rw [(q.bottom hr).1] at hh
  have hi := (div_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ht.le)).trans_lt hh
  rw [lt_div_iff₀ (sub_pos.mpr ht')] at hi
  linarith

theorem right_pos (hr : Admissible p.R) (ha : a ∈ Icc (-A) A) (ht : 0 < a) : 0 < B a := by
  obtain ⟨t,ht,ht'⟩ := exists_between ht
  exact (q.nonneg hr ⟨by linarith [q.horizontal_pos],ht'.le.trans ha.2⟩).trans_lt
    (q.strict_right hr ha ht ht')

end ScalarSections

theorem compact_positive {X : Type*} [TopologicalSpace X] {U : Set X}
    (hc : IsCompact U) {f : X → ℝ} (hf : ContinuousOn f U) (hp : ∀ x ∈ U, 0 < f x) :
    ∃ c > 0, ∀ x ∈ U, c ≤ f x := by
  by_cases h : U.Nonempty
  · obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn h hf
    exact ⟨_,hp x hx,fun _ hy => hm hy⟩
  exact ⟨1,one_pos,fun x hx => (h ⟨x,hx⟩).elim⟩

end FoldManifolds

