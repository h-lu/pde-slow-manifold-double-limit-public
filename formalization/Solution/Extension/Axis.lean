module
public import Solution.Extension.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontal segments in the closed range and the left-hand sign of the reaction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}

namespace RangeBox
variable (h : RangeBox p E₀)
include h

theorem at_zero (ha : ∀ e ∈ Ioc 0 E₀, (a,p.b,e) ∈ cutRange p E₀) :
    (a,p.b,0) ∈ cutRange p E₀ := by
  have hc : Continuous (fun e : ℝ => (a,p.b,e)) := by fun_prop
  have hx : (0:ℝ) ∈ closure (Ioc 0 E₀) := by
    rw [closure_Ioc h.time.1.ne]
    exact left_mem_Icc.mpr h.time.1.le
  exact (closure_minimal (show Ioc 0 E₀ ⊆ (fun e => (a,p.b,e)) ⁻¹' cutRange p E₀
    from fun _ hu => ha _ hu) (isClosed_closure.preimage hc)) hx

theorem segment (he : e ∈ Ioc 0 E₀) (hx : x ∈ finiteRange p E₀) (ha : a ∈ Icc x.1 0) :
    (a,p.b,e) ∈ cutRange p E₀ := by
  obtain ⟨e',_,t,_,_,_,w,_,s,hs,rfl⟩ := hx
  let F := fun t : ℝ => field p (cut p (t • w.fst)) s
  have hc : Continuous F := (continuous_eval_field h.order h.length).comp
    (((cut_continuous h.cutoff h.radius).comp
      (continuous_id.smul continuous_const)).prodMk continuous_const)
  have h₀ : F 0 = 0 := by
    unfold F
    rw [zero_smul,cut_inside p h.cutoff h.radius (by simpa using h.radius.le : ‖(0:X)‖ ≤ p.d),
      ← flat_zero,field_flat]
  have h₁ : F 1 ≤ a := by unfold F; rw [one_smul]; exact ha.1
  obtain ⟨c,_,heq⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    ⟨h₁,ha.2.trans_eq h₀.symm⟩
  have hh := h.full he (h.zero_time he.1) (w := pt (c • w.fst) 0) (by rfl) hs
  change (F c,field p (flat (clock p e 0) + cut p 0) s,e) ∈ _ at hh
  rwa [heq,cut_inside p h.cutoff h.radius (by simpa using h.radius.le : ‖(0:X)‖ ≤ p.d),
    add_zero,field_flat,clock,mul_zero,sub_zero] at hh

theorem left (he : e ∈ Ioc 0 E₀) (hx : x ∈ cutRange p E₀) (ha : a ∈ Ioc x.1 0) :
    (a,p.b,e) ∈ cutRange p E₀ := by
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx
    (Prod.fst ⁻¹' Iio a) (continuous_fst.continuousAt.preimage_mem_nhds (gt_mem_nhds ha.1))
  exact h.segment he hy' ⟨(show y.1 < a from hy).le,ha.2⟩

theorem center (hx : x ∈ cutRange p E₀) (ha : a ∈ Icc x.1 0) :
    (a,p.b,0) ∈ cutRange p E₀ := by
  rcases ha.2.eq_or_lt with rfl|ha₀
  · exact h.at_zero fun _ he => h.horizontal he (by simpa using h.radius.le)
  have hc : Continuous (fun u : ℝ => (u,p.b,(0:ℝ))) := by fun_prop
  have hz : a ∈ closure (Ioc x.1 0) := by
    rw [closure_Ioc (ha.1.trans_lt ha₀).ne]
    exact ha
  exact (closure_minimal (show Ioc x.1 0 ⊆ (fun u => (u,p.b,(0:ℝ))) ⁻¹' cutRange p E₀
    from fun _ hu => h.at_zero fun _ he => h.left he hx hu) (isClosed_closure.preimage hc)) hz

end RangeBox

theorem SectionBox.scalar_box (h : SectionBox p A V L b) : ScalarSections p A V b := by
  refine ⟨h.sections,h.upper,h.vertical,fun x hx => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.box x hx
  refine ⟨h₁,h₂,h₃,fun v hv => ?_⟩
  obtain ⟨hf,_,_,he,hd⟩ := h₄ v hv
  exact ⟨hf,he,fun hu => (hasDerivAt_fast_v hf).deriv.symm.trans_lt (hd (.inl hu))⟩

theorem SectionBox.left_pos (h : SectionBox p A V L b) (hr : Admissible p.R)
    (ha : |a| ≤ A) (hu : a < ub p) : 0 < p.R.f (a,p.b,0) := by
  have hz : (0:ℝ) ∈ Icc (-A) A := abs_le.mp (by simpa using h.apos.le)
  have hv : p.b ∈ Icc (-V) V := abs_le.mp (by rw [abs_of_pos h.sections.1]; exact h.vertical.le)
  have hb := (h.box _ (abs_le.mp ((le_max_left _ _).trans h.upper.le))).2.2.2 _ hv
  have he := hb.2.2.2.1.mp h.sections.base.2
  apply h.scalar_box.below (abs_le.mp ha) hv
  have hs := h.scalar_box.convex.slope_strict_mono_adjacent (abs_le.mp ha) hz hu
    h.sections.negative
  rw [← he,(h.scalar_box.bottom hr).1] at hs
  have h₀ : (0-p.b)/(0-ub p) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr h.sections.1) (sub_pos.mpr h.sections.negative)
  have h' := (div_lt_iff₀ (sub_pos.mpr hu)).mp (hs.trans h₀)
  simpa using h'

end FoldManifolds
