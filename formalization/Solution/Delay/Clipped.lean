module
public import Solution.Delay.Duration
public import Solution.Outgoing.Quadratic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The running minimum of the critical graph
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {K b C M e t u v s r a c A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
variable {f g F G φ ψ Ω φ' ψ' : ℝ → ℝ} {α β γ Δ R₀ ι ρ D₃ D₄ T t₀ t₁ s₀ s₁ : ℝ}
variable {x y : X} {Y Z : Path} {z w z' : W}
variable {d : FrozenPlan p K} {a' b' : ℝ}
namespace BranchPlan
variable (h : BranchPlan d)

def clipped (n : ℕ) (a : ℝ) (z : W) := d.B n (par (min a (h.af n z)) z)

def verticalCost (r : ℝ) := 3*h.C*r

theorem B_wave (n : ℕ) (ha : |a| < d.A) (hr : r ≤ h.Z₀) (hz : ‖z‖ < r) (hw : ‖w‖ < r) :
    |d.B n (par a z)-d.B n (par a w)| ≤ h.verticalCost r*‖z-w‖ := by
  have hi := hr.trans h.room.2
  have ht := (h.jets n).remainder (meanDomain_convex _ _) (h.inside ha (hw.trans_le hi))
    (h.inside ha (hz.trans_le hi))
  rw [par_sub,sub_self,par_norm,Real.norm_eq_abs] at ht
  have hh := (h.jets n).derivative.diff (meanDomain_convex _ _)
    (h.toZeroPlan.flat_mem ha) (h.inside ha (hw.trans_le hi))
  rw [par_sub,sub_self,sub_zero,par_norm] at hh
  have he := (ContinuousLinearMap.le_opNorm _ (par 0 (z-w))).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  rw [sub_apply,h.fluctuation_derivative n ha,sub_zero,par_norm,
    Real.norm_eq_abs] at he
  have he' := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw.le h.pos.le) (norm_nonneg _))
  have ht' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((norm_sub_le z w).trans (add_le_add hz.le hw.le)) (norm_nonneg (z-w))) h.pos.le
  unfold verticalCost
  linarith [abs_sub_abs_le_abs_sub (d.B n (par a z)-d.B n (par a w))
    (fderiv ℝ (d.B n) (par a w) (par 0 (z-w)))]

theorem left_growth (n : ℕ) (hz : ‖z‖ < h.Z₀) (ha : |a| < d.A) (ha' : |a'| < d.A)
    (haa : a' ≤ a) (hleft : a ≤ h.af n z) :
    d.B n (par a z) + h.c/2*(a'-a)^2 ≤ d.B n (par a' z) := by
  let F := fun x => d.B n (par x z) - h.c/2*(x-a)^2
  have hu := hz.trans_le h.room.2
  have hI (x) (hx : x ∈ Icc a' a) : |x| < d.A :=
    abs_lt.mpr ⟨(abs_lt.mp ha').1.trans_le hx.1,hx.2.trans_lt (abs_lt.mp ha).2⟩
  have hd (x) (hx : x ∈ Icc a' a) :
      HasDerivAt F (horizontal (d.B n) (par x z)-h.c*(x-a)) x := by
    convert (horizontal_deriv (h.jets n) (h.inside (hI x hx) hu)).sub
      ((((hasDerivAt_id' x).sub_const a).fun_pow 2).const_mul (h.c/2)) using 1
    ring
  have hm : AntitoneOn F (Icc a' a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    obtain ⟨hf,hf'⟩ := h.minimizer n hu
    linarith [h.slope_increase n hu (hI x hx') hf (hx'.2.trans hleft),
      mul_le_mul_of_nonneg_left hleft h.cpos.le]
  simpa [F,le_sub_iff_add_le] using hm (left_mem_Icc.mpr haa) (right_mem_Icc.mpr haa) haa

theorem clipped_growth (n : ℕ) (hz : ‖z‖ < h.Z₀) (ha : |a| < d.A) (ha' : |a'| < d.A)
    (haa : a' ≤ a) :
    h.clipped n a z + h.c/2*(a'-min a (h.af n z))^2 ≤ d.B n (par a' z) := by
  unfold clipped
  rcases le_total a (h.af n z) with hl|hl
  · rw [min_eq_left hl]
    exact h.left_growth n hz ha ha' haa hl
  rw [min_eq_right hl,add_comm]
  exact le_sub_iff_add_le.mp (h.displacement_bounds n hz ha').1

theorem clipped_le (n : ℕ) (hz : ‖z‖ < h.Z₀) (ha : |a| < d.A) (ha' : |a'| < d.A)
    (haa : a' ≤ a) : h.clipped n a z ≤ d.B n (par a' z) :=
  (le_add_of_nonneg_right (mul_nonneg (half_pos h.cpos).le (sq_nonneg _))).trans
    (h.clipped_growth n hz ha ha' haa)

theorem min_inside (n : ℕ) (hz : ‖z‖ < h.Z₀) (ha : |a| < d.A) :
    |min a (h.af n z)| < d.A := by
  rcases min_choice a (h.af n z) with e|e <;> rw [e]
  · exact ha
  · exact (h.minimizer n (hz.trans_le h.room.2)).1

theorem clipped_compare (n : ℕ) (ha : |a| < d.A) (ha' : |a'| < d.A) (haa : a' ≤ a)
    (hr : r ≤ h.Z₀) (hz : ‖z‖ < r) (hw : ‖w‖ < r) :
    h.clipped n a z - h.clipped n a' w ≤ h.verticalCost r*‖z-w‖ := by
  have hh := h.min_inside n (hw.trans_le hr) ha'
  exact (sub_le_sub_right (h.clipped_le n (hz.trans_le hr) ha hh
    ((min_le_left _ _).trans haa)) _).trans (abs_le.mp (h.B_wave n hh hr hz hw)).2

end BranchPlan

end FoldManifolds
