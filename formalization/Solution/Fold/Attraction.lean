module
public import Solution.Fold.Left
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Attraction degenerates at most linearly in the square root of height
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}

theorem FrozenPlan.speed_derivative (d : FrozenPlan p K) (n : ℕ) {a : ℝ} {v : X}
    (ha : |a| < d.A) (hv : |v 0| ≤ d.V) (hz : ‖tail v‖ < d.Z) :
    HasDerivAt (fun t => d.speed n (par t v))
      (fderiv ℝ (d.velocity n) (par a (tail v),v 0) (par 1 0,0)) a := by
  obtain ⟨_,_,hm⟩ := d.velocity_jets
  have hd := ((hm n).hasFDerivAt (x := (par a (tail v),v 0)) ⟨ha.le,hz,hv⟩).comp_hasDerivAt
    a ((par_hasDerivAt a (tail v)).prodMk (hasDerivAt_const a (v 0)))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (abs_lt.mp ha).1 (abs_lt.mp ha).2] with t ht
  rw [Function.comp_apply,d.velocity_eq _ (abs_lt.mpr ht).le hv hz,vOf_decompose]

namespace BranchPlan
variable (h : BranchPlan d) {n : ℕ} {v : X}

def attraction := h.c * (Real.sqrt (h.C/2))⁻¹ * h.m
theorem attraction_pos : 0 < h.attraction :=
  mul_pos (mul_pos h.cpos (inv_pos.mpr (Real.sqrt_pos.mpr (half_pos h.pos)))) (h.root 0).pos

theorem slope_left (hv : v ∈ h.strip n) :
    h.c * (Real.sqrt (h.C/2))⁻¹ * Real.sqrt (h.gap n v) ≤
      -horizontal (d.B n) (par (h.left n v) (tail v)) := by
  have hz := hv.2.1.trans_le h.room.2
  have hc := (h.minimizer n hz)
  have ha := (h.left_inside hv).trans_le h.withinA
  have hx := h.sqrt_mem hv
  have hf := h.factor_bounds n hv.2.1 hx
  have hl : h.left n v ≤ h.af n (tail v) := by
    rw [h.left_eq hv]; exact sub_le_self _ (h.inverse _ hv.2.1 hx).1.1
  have hi := h.slope_increase n hz ha hc.1 hl
  rw [hc.2,zero_sub] at hi
  refine le_trans ?_ hi
  rw [left,sub_sub_cancel,mul_assoc,mul_comm _ (Real.sqrt (h.gap n v))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf.1 hx.1) h.cpos.le

theorem attracts (hv : v ∈ h.strip n) :
    deriv (fun t => d.speed n (par t v)) (h.left n v) ≤
      -h.attraction * Real.sqrt (h.gap n v) := by
  let u := par (h.left n v) (tail v)
  have ha := (h.left_inside hv).trans_le h.withinA
  have hu : u ∈ meanDomain d.A h.Z := ⟨ha,hv.2.1.trans_le h.zle⟩
  have he : d.B n u = v 0 := h.left_root hv
  have hs := (h.root n).slope _ hu
  have ht := h.tangent n hu (par 1 0)
  rw [he,verticalD] at hs
  rw [he,show (par 1 0,fderiv ℝ (d.B n) u (par 1 0)) =
      (par 1 0,(0:ℝ)) + horizontal (d.B n) u • ((0:D),(1:ℝ)) by
        simp [Prod.smul_mk,horizontal],map_add,map_smul,smul_eq_mul] at ht
  rw [(d.speed_derivative n ha hv.1.le (hv.2.1.trans_le h.zslow)).deriv]
  have hi := mul_le_mul (h.slope_left hv) (neg_le_neg_iff.mpr hs)
  have hp := h.cpos
  have hq := (h.root n).pos
  have hd := hi (by simpa using hq.le) (le_trans (by positivity) (h.slope_left hv))
  change fderiv ℝ (d.velocity n) (u,v 0) (par 1 0,0) ≤ _
  unfold u at *
  unfold attraction
  linarith

end BranchPlan

end FoldManifolds
