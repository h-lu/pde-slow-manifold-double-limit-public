module
public import Solution.Extension.Costs
public import Solution.Traverse.Models
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Keeping one common graph box in the original and extended reactions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
variable {Y Z G : Path} {τ σ c H η D₀ : ℝ} {m m' : Frame} {P₀ : ℝ → ℝ}
  {k : Critical} {d : Bounds} {S : Family} {w₀ w₁ : W} {x₀ : FoldManifolds.D}
variable {Y₀ : ℝ} {u₀ v₀ y₀ : X} {h₀ : FrozenPlan p K}

theorem RangeExtension.section_box (h : RangeExtension p A V E₀ R) (hr : RangeBox p E₀)
    (hs : SectionBox p A V L b) : SectionBox (viaReaction p R) A V L b := by
  refine ⟨h.sections hr hs,?_,hs.vertical,hs.rate,hs.gap,fun a ha => ?_⟩
  · change max |ub {p with R := R}| p.ρ < A
    rw [h.base hr hs]
    exact hs.upper
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs.box a ha
  refine ⟨h₁,h₂,h₃,fun v hv => ?_⟩
  obtain ⟨_,_,h₅,h₆,h₇⟩ := h₄ v hv
  rw [← h.horizontal_deriv hs ha hv] at h₅
  rw [← (h.frozen.values _ (abs_le.mpr ha) _ (abs_le.mpr hv)).1] at h₆
  exact ⟨h.fast.contDiffAt,h.slow.contDiffAt,h₅,h₆,
    fun he => (h.vertical_deriv hs ha hv).trans_lt (h₇ he)⟩

def FrozenPlan.extendReaction (d : FrozenPlan p K) (h : RangeExtension p d.A₂ d.V₂ E₀ R)
    (hr : RangeBox p E₀) : FrozenPlan (viaReaction p R) K := by
  refine ⟨d.order,d.length,d.alg,d.A₂,d.V₂,d.L,d.b,h.section_box hr d.tests,d.A,d.V,?_,
    d.vertical,d.range,d.A₁,d.V₁,d.hA,d.hV,d.R,⟨d.ext.fast,d.ext.slow,?_⟩,d.θ,d.fix,
    d.Y,d.Z,d.M,d.r,d.ypos,d.zpos,d.fast,d.slow,d.strict,fun n => ?_⟩
  · change max |ub {p with R := R}| p.ρ < d.A
    rw [h.base hr d.tests]
    exact d.upper
  · intro a ha v hv
    have he := h.frozen.values _ (ha.trans d.hA.le) _ (hv.trans d.hV.le)
    have hg := d.ext.values _ ha _ hv
    exact ⟨hg.1.trans he.1.symm,hg.2.trans he.2.symm⟩
  · have hp := d.history n
    have hg := hp.range
    refine ⟨hp.open_set,hp.convex,⟨⟨hg.pos,hg.low,hg.high⟩,hg.last⟩,hp.lip,fun x hx => ?_,
      hp.jets,hp.small⟩
    have hf := hp.force x hx
    exact ⟨hf.radius,hf.lip,⟨hf.gap.pos,hf.gap.low,hf.gap.high⟩,hf.cont,hf.size,hf.high,hf.bound⟩

structure CommonRange (p : Data) (R : Reaction) (K A V E₀ : ℝ) (d : Bounds) (Y₀ : ℝ) : Prop where
  actual : RangeBox p E₀
  extension : RangeExtension p A V E₀ R
  box : ∃ L b, SectionBox p A V L b
  alg : AlgebraBound p K
  room : d.A + K*Y₀ < A
  vertical : d.V + K*d.Z < V

theorem FrozenPlan.commonRange (d : FrozenPlan p K) (h : RangeExtension p d.A₂ d.V₂ E₀ R)
    (hr : RangeBox p E₀) (u : BranchPlan (d.extendReaction h hr)) (c C : ℝ) :
    CommonRange p R K d.A₂ d.V₂ E₀ (u.box c C) d.Y :=
  ⟨hr,h,⟨_,_,d.tests⟩,d.alg,(add_le_add_left u.withinA (K*d.Y)).trans_lt (d.fast.trans d.hA),
    (add_le_add_right (mul_le_mul_of_nonneg_left u.zslow d.kpos.le) d.V).trans_lt
      (d.slow.trans d.hV)⟩
namespace CommonRange
variable (h : CommonRange p R K A V E₀ d Y₀)
include h

theorem resize (r : ℝ) : CommonRange {p with r := r} R K A V E₀ d Y₀ := by
  obtain ⟨L,b,hb⟩ := h.box
  exact ⟨h.actual.resize r,h.extension.resize r,⟨_,_,hb.resize r⟩,h.alg,h.room,h.vertical⟩

theorem margins : FieldMargins p K Y₀ d := by
  obtain ⟨_,_,hb⟩ := h.box
  exact hb.margins h.room h.vertical

theorem base : ub (viaReaction p R) = ub p := by
  obtain ⟨_,_,hb⟩ := h.box
  exact h.extension.base h.actual hb

theorem fields (ha : |a| < d.A) (hv : |v| < d.V) (hw : ‖w₀‖ < d.Z)
    (hy : ‖y₀‖ < Y₀) :
    SameValues p R 0 (pt (flat a+y₀) (vOf v w₀)) := by
  obtain ⟨_,_,hb⟩ := h.box
  have hK := zero_le_one.trans h.alg.1
  exact h.extension.frozen_values h.actual hb
    (physical_flat h.actual.order h.actual.length h.alg
      ((add_le_add ha.le (mul_le_mul_of_nonneg_left hy.le hK)).trans h.room.le)
      ((add_le_add hv.le (mul_le_mul_of_nonneg_left ((norm_ext w₀).le.trans hw.le) hK)).trans
        h.vertical.le))

end CommonRange

end FoldManifolds

