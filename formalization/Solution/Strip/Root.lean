module
public import Solution.Traverse.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform distance to the entrance equilibrium along the lower branch
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K B r R c C δ t : ℝ} {d : FrozenPlan p K}
  {h : BranchPlan d} {κ : ℕ → Critical} {S : Family} {n : ℕ} {w : W}

variable {v : X}

theorem sqrt_right_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    |Real.sqrt x - Real.sqrt y| ≤ (Real.sqrt y)⁻¹ * |x-y| := by
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hy)]
  refine (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (Real.sqrt_nonneg x)) (abs_nonneg _)).trans_eq ?_
  rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)),
    ← abs_mul,← sq_sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy.le]

namespace BranchPlan
variable (f : BranchPlan d)

theorem flat_mem (n : ℕ) : flat p.b ∈ f.strip n := by
  have hi := (f.entry n (show ‖(0:W)‖ < f.Z₀ by simpa using f.room.1)).1
  rwa [atBase,vOf,ext_zero,add_zero] at hi

theorem gap_error (hv : v ∈ f.strip n) :
    |f.gap n v-p.b| ≤ (1 + f.bendLip)*‖v-flat p.b‖ := by
  have ht := f.level_lipschitz n (hv.2.1.trans_le f.room.2)
    (show ‖(0:W)‖ < f.rad by simpa using f.rpos)
  have hh := norm_tail_le (v-flat p.b)
  rw [show tail (v-flat p.b) = tail v-tail (flat p.b) from tailCL.map_sub _ _,tail_flat,sub_zero] at hh
  rw [FoldPlan.level_zero,sub_zero,sub_zero] at ht
  have h₀ := coord_le (v-flat p.b) 0
  simp only [lp.coeFn_sub,Pi.sub_apply,flat_apply,ite_true] at h₀
  rw [gap,sub_right_comm,add_mul,one_mul]
  exact (abs_sub _ _).trans (add_le_add h₀
    (ht.trans (mul_le_mul_of_nonneg_left hh f.bendLip_pos.le)))

def launchSlope :=
  f.C/f.c + f.distanceCost*((Real.sqrt p.b)⁻¹*(1+f.bendLip) + d.A*f.sqrtCost)

theorem launchSlope_pos : 0 < f.launchSlope := by
  have := d.apos
  have := f.cpos
  have := f.pos
  have := f.distanceCost_pos
  have := f.bendLip_pos
  have := f.sqrtCost_pos
  unfold launchSlope; positivity

theorem launch_left (hv : v ∈ f.strip n) :
    |f.left n v-ub p| ≤ f.launchSlope*‖v-flat p.b‖ := by
  have hw := f.flat_mem n
  have hh := norm_tail_le (v-flat p.b)
  rw [show tail (v-flat p.b) = tail v-tail (flat p.b) from tailCL.map_sub _ _] at hh
  have h₁ := (f.af_lipschitz n (hv.2.1.trans_le f.room.2) (hw.2.1.trans_le f.room.2)).trans
    (mul_le_mul_of_nonneg_left hh (div_pos f.pos f.cpos).le)
  have h₂ := f.offset_lipschitz n hv.2.1 hw.2.1 (f.sqrt_mem hv) (f.sqrt_mem hw)
  have h₃ : f.gap n (flat p.b) = p.b := by simp [gap]
  have h₄ := (sqrt_right_lip hv.2.2.1 d.tests.sections.1).trans
    (mul_le_mul_of_nonneg_left (f.gap_error hv) (by positivity))
  rw [h₃] at h₂
  have h₅ := h₂.trans (mul_le_mul_of_nonneg_left (add_le_add h₄
    (mul_le_mul_of_nonneg_left hh (mul_pos d.apos f.sqrtCost_pos).le)) f.distanceCost_pos.le)
  rw [← f.flat_left n,f.left_eq hv,f.left_eq hw,sub_sub_sub_comm,h₃]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₅).trans_eq ?_)
  unfold launchSlope; ring

theorem launch_field (hv : v ∈ f.strip n) :
    ‖f.field n v-flat (ub p)‖ ≤ (f.launchSlope + d.C)*‖v-flat p.b‖ := by
  have ht : ‖Q v‖ < d.Z := by
    rw [← ext_tail,norm_ext]; exact hv.2.1.trans_le f.zslow
  have hh : ‖Q v‖ ≤ ‖v-flat p.b‖ := by
    have hi := norm_Q_le (v-flat p.b)
    rw [Q_sub,show Q (flat p.b) = 0 by simp [Q],sub_zero] at hi
    exact hi
  have hi := d.graph_bound n (x := par (f.left n v) v) ⟨hv.1.trans d.vroom,ht⟩
  rw [field,add_sub_right_comm,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (hi.trans (mul_le_mul_of_nonneg_left hh (d.graph_jets n).nn)))
  rw [← show flat (f.left n v - ub p) = flat (f.left n v)-flat (ub p) from
    flatLI.map_sub _ _,norm_flat]
  exact f.launch_left hv

end BranchPlan

end FoldManifolds
