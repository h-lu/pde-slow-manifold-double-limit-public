module
public import Solution.CenterAge.Contact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform heat localization at the actual contact
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {k : Critical} {d : Bounds} {Y a b α t T R η δ C e : ℝ} {z w : W}
  {n m : ℕ} {S : Family}

theorem first_retained (hm : 2 ≤ m) (a : ℝ) : P m (ext (a • axis 0)) = ext (a • axis 0) := by
  apply eq_of_coords
  rintro (_|_|j)
  · simp [P_apply]
  · rw [P_apply,ite_eq_left (show keeps m 1 from .inr (by omega))]
  · simp [P_apply]

theorem Reduced.contact_distance (h : Reduced p n d k w) (hf : FlatPair p.R)
    (hb : 0 < p.b) (hπ : p.L = Real.pi) (m : ℕ) (a : ℝ) :
    ‖tail (contact k w) - (Real.exp (-(k.T w))*a) • axis 0‖ ≤
      ‖P m (ext w) - ext (a • axis 0)‖ + Real.exp (-μ p m*(k.T w))*‖w‖ := by
  let t := k.T w
  have ht : 0 ≤ t := ((half_pos hb).trans h.1).le
  let x := P m (ext w) - ext (a • axis 0)
  let y := ext w - P m (ext w)
  have hy : P m y = 0 := by unfold y; rw [P_sub,P_idem,sub_self]
  have hg : ext (tail (contact k w) - (Real.exp (-t)*a) • axis 0) =
      fieldHeat (μ p) t x + fieldHeat (μ p) t y := by
    apply eq_of_coords
    intro j
    rw [lp.coeFn_add,Pi.add_apply,fieldHeat_apply (μ_nonneg p) ht,fieldHeat_apply (μ_nonneg p) ht,
      ← mul_add,← Pi.add_apply,← lp.coeFn_add]
    have he : x+y = ext w - ext (a • axis 0) := by unfold x y; abel
    rw [he]
    cases j with
    | zero => simp
    | succ j =>
      rw [ext_succ,lp.coeFn_sub,Pi.sub_apply,contact,h.heat_formula hf (right_mem_Icc.mpr ht)]
      cases j <;> simp [t,μ_pi p hπ]
      ring
  rw [← norm_ext (tail (contact k w) - _),hg]
  refine (norm_add_le _ _).trans (add_le_add (fieldHeat_nn_le (μ_nonneg p) ht _) ?_)
  exact (fieldHeat_off (μ_nonneg p) (fun _ hj => μ_mono p hj) ht hy).trans
    (mul_le_mul_of_nonneg_left ((prefix_tail_le m _).trans_eq (norm_ext w)) (Real.exp_pos _).le)

theorem MiddleCut.tail_heat (h : MiddleCut p e m) (he : 0 < e) (hb : 0 < p.b)
    (ht : p.b/2 ≤ t) (hη : 0 < η) (hr : e*R ≤ η*(A₀*(p.b/2))) :
    Real.exp (-μ p m*t)*R ≤ η := by
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have h₁ : A₀*(p.b/2) ≤ e*(μ p m*t) := by
    rw [← mul_assoc]
    exact mul_le_mul h.lower ht (half_pos hb).le (mul_nonneg he.le (μ_nonneg p m))
  apply le_of_mul_le_mul_left _ he
  have h₂ := mul_le_mul_of_nonneg_left h₁ hη.le
  have h₃ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp (μ p m*t))) (mul_pos he hη).le
  linarith only [hr,h₂,h₃]

end FoldManifolds
