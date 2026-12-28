module
public import Solution.CenterAge.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The projected nonconstant modes and the exact mean equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {k : Critical} {d : Bounds} {Y a b α t T R η δ C e : ℝ} {z w : W}
  {n m : ℕ} {S : Family}

theorem quadratic_retained_bound (p : Data) (hh : 1/2 < p.h) (hL : 0 < p.L) (hπ : p.L = Real.pi) (hf : p.R.f = (quadratic 2).f)
    {u v : X} (h : Elliptic p n u v) :
    ‖u‖ ≤ |u 0| + ‖Q v‖ + productScale p * ‖u‖^2 + 2*(productScale p * ‖v‖^2) := by
  let y := mulX p u u - Q v - (2:ℝ) • mulX p v v
  have he : ‖Q u‖ ≤ ‖y‖ := by
    apply norm_le_of_coords
    intro j
    by_cases hj : j = 0
    · subst j; simp [Q,P_one]
    have hμ : 1 ≤ μ p j := by
      rw [μ_pi p hπ]
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      nlinarith
    by_cases hk : keeps n j
    swap
    · have hz : u j = 0 := by
        have hz : P n u = u := h.2.1.1
        exact (congrArg (fun z : X => z j) hz).symm.trans (by rw [P_apply,ite_eq_right hk])
      simp [Q,P_one,hj,hz]
    have he := h.2.2.2 j
    rw [force,ite_eq_left hk,hf,quadratic_mode p hh hL] at he
    have h₀ : y j = μ p j * u j := by
      rw [he]
      simp only [y,Q,P_one,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul,flat_apply,ite_eq_right hj,sub_zero]
    rw [h₀,abs_mul,abs_of_nonneg (zero_le_one.trans hμ)]
    simpa [Q,P_one,hj] using (le_mul_of_one_le_left (abs_nonneg (u j)) hμ)
  have hv : ‖(2:ℝ) • mulX p v v‖ ≤ 2*(productScale p * ‖v‖^2) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (mulX_sq p hh hL _) (by norm_num)
  have h₁ := norm_le_norm_sub_add u (P 1 u)
  rw [P_one,norm_flat] at h₁
  change ‖u - P 1 u‖ ≤ _ at he
  rw [P_one] at he
  unfold y at he
  linarith [norm_sub_le (mulX p u u - Q v) ((2:ℝ) • mulX p v v),
    norm_sub_le (mulX p u u) (Q v),mulX_sq p hh hL u]

theorem quadratic_retained_mean (p : Data) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hf : p.R.f = (quadratic 2).f) {u v : X} (h : Elliptic p n u v) :
    v 0 = ‖lower p 0 u‖^2 - 2*‖lower p 0 v‖^2 := by
  have ht := h.2.2.2 0
  rw [μ_zero,zero_mul,force,ite_eq_left (show keeps n 0 from by cases n <;> simp [keeps,pde]),hf,
    quadratic_mode p hh hL,average_sq p hh hL,average_sq p hh hL] at ht
  linarith


end FoldManifolds
