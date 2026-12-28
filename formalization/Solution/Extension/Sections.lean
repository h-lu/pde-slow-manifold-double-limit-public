module
public import Solution.Extension.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar tests including the derivatives at the boundary of the entire frozen rectangle
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
namespace RangeExtension
variable (h : RangeExtension p A V E₀ R) (hr : RangeBox p E₀) (hs : SectionBox p A V L b)
include h

include hs
theorem horizontal_deriv (ha : a ∈ Icc (-A) A) (hv : v ∈ Icc (-V) V) :
    deriv (fun u => R.f (u,v,0)) a = deriv (fun u => p.R.f (u,v,0)) a := by
  have hh := uniqueDiffOn_Icc (neg_lt_self hs.apos) _ ha
  have hf := hs.original (abs_le.mpr ha) (abs_le.mpr hv)
  rw [← (hasDerivAt_fast_u (R := R) h.fast.contDiffAt).differentiableAt.derivWithin hh,
    ← (hasDerivAt_fast_u hf.1).differentiableAt.derivWithin hh]
  exact derivWithin_congr (fun u hu => (h.frozen.values _ (abs_le.mpr hu) _ (abs_le.mpr hv)).1)
    (h.frozen.values _ (abs_le.mpr ha) _ (abs_le.mpr hv)).1

theorem vertical_deriv (ha : a ∈ Icc (-A) A) (hv : v ∈ Icc (-V) V) :
    deriv (fun u => R.f (a,u,0)) v = deriv (fun u => p.R.f (a,u,0)) v := by
  have hh := uniqueDiffOn_Icc (neg_lt_self hs.vpos) _ hv
  have hf := hs.original (abs_le.mpr ha) (abs_le.mpr hv)
  rw [← (hasDerivAt_fast_v (R := R) h.fast.contDiffAt).differentiableAt.derivWithin hh,
    ← (hasDerivAt_fast_v hf.1).differentiableAt.derivWithin hh]
  exact derivWithin_congr (fun u hu => (h.frozen.values _ (abs_le.mpr ha) _ (abs_le.mpr hu)).1)
    (h.frozen.values _ (abs_le.mpr ha) _ (abs_le.mpr hv)).1

include hr
theorem slopes : pb {p with R := R} = pb p ∧ qb {p with R := R} = qb p := by
  have ha : |ub p| ≤ A := (le_max_left _ _).trans hs.upper.le
  have hv : |p.b| ≤ V := by rw [abs_of_pos hr.entry]; exact hs.vertical.le
  rw [pb,pb,qb,qb,h.base hr hs]
  exact ⟨h.horizontal_deriv hs (abs_le.mp ha) (abs_le.mp hv),
    h.vertical_deriv hs (abs_le.mp ha) (abs_le.mp hv)⟩

theorem entry : ∀ᶠ e in 𝓝[>] (0:ℝ), entryRoot {p with R := R} e = entryRoot p e := by
  obtain ⟨D,hD,hj⟩ := hs.scalar_box.prepared
  have hu : |ub p| < p.d := (le_max_left _ _).trans_lt hs.sections.2.2.1
  have hb : ∀ᶠ e in 𝓝[>] (0:ℝ), |ub p| + D*e < p.d :=
    ((show Continuous (fun t => |ub p| + D*t) by fun_prop).continuousAt (x := 0) |>.eventually
      (gt_mem_nhds (by simpa using hu))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hj,hb,Ioc_mem_nhdsGT hr.time.1,(h.no_extra hr (baseSlope p)).filter_mono
    (nhdsWithin_mono _ Ioi_subset_Ici_self)] with e he hd he' hn
  funext u
  apply propext
  rw [entryRoot,entryRoot,(h.slopes hr hs).1,(h.slopes hr hs).2]
  change u ∈ rootWindow p ∧ R.f (u,p.b,e) = _ ↔ _
  rw [mul_div_assoc]
  refine ⟨fun hu' => ⟨hu'.1,hn u hu'.1 hu'.2⟩,fun hu' => ⟨hu'.1,?_⟩⟩
  have ht : u = ai p e := he.1.unique (by simpa [entryRoot,mul_div_assoc] using hu')
    (Classical.epsilon_spec he.1.exists)
  have h' : |u| ≤ p.d := by
    rw [ht]
    linarith only [he.2,hd,show |ai p e| ≤ |ub p| + |ai p e-ub p| by
      simpa using abs_add_le (ub p) (ai p e-ub p)]
  exact (h.small_axis hr h' ⟨he'.1.le,he'.2⟩).trans hu'.2

theorem sections : Sections {p with R := R} := by
  have hn := h.base hr hs
  have hu := h.slopes hr hs
  refine ⟨hr.entry,hs.sections.2.1,by rw [hn]; exact hs.sections.2.2.1,h.root hr hs,
    hu.1.trans_lt hs.sections.2.2.2.2.1,hu.2.trans_lt hs.sections.2.2.2.2.2.1,?_,
    A,by rw [hn]; exact hs.upper,V,hs.vertical,L,hs.rate,hs.gap,b,fun a ha => ?_⟩
  · filter_upwards [h.entry hr hs,hs.sections.2.2.2.2.2.2.1] with e he hh
    rw [he]; exact hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs.box a ha
  refine ⟨h₁,h₂,h₃,fun v hv => ?_⟩
  obtain ⟨_,_,h₅,h₆,h₇⟩ := h₄ v hv
  exact ⟨h.fast.contDiffAt,h.slow.contDiffAt,by rw [← h.horizontal_deriv hs ha hv] at h₅; exact h₅,
    by rw [← (h.frozen.values _ (abs_le.mpr ha) _ (abs_le.mpr hv)).1] at h₆; exact h₆,
    fun he => (h.vertical_deriv hs ha hv).trans_lt (h₇ he)⟩

end RangeExtension

end FoldManifolds
