module
public import Solution.Spectral.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic forces, averaged squares and the elliptic estimate
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable (p : Data)

def mulX (u v : X) := pack (mode p (fun x => x.1 * x.2.1) 0 (pt u v))

theorem lower_flat {s : ℝ} (hs : s ≤ p.h) (b : ℝ) : lower p s (flat b) = flat b := by
  exact eq_of_coords fun j => by cases j <;> simp [lower_coord p hs]

theorem lower_norm_mean {s : ℝ} (hs : s ≤ p.h) (u : X) :
    ‖lower p s u‖ ≤ |u 0| + (q p 1)^((s-p.h)/2) * ‖u‖ := by
  have h := lower_tail_estimate p hs u 1
  rw [P_one, lower_sub p hs, lower_flat p hs] at h
  have h' := norm_le_norm_sub_add (lower p s u) (flat (u 0))
  rw [norm_flat] at h'
  linarith

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem mulX_apply (u v : X) (j : ℕ) :
    mulX p u v j = (q p j)^(p.h/2) * productCoeff p u v j :=
  pack_apply (mode_product_bound p hh hL (i := p.h) ⟨by linarith,le_rfl⟩ u v).1 j

theorem mulX_bound (u v : X) : ‖mulX p u v‖ ≤ productScale p * ‖u‖ * ‖v‖ := by
  simpa only [mulX,lower_self] using
    (mode_product_bound p hh hL (i := p.h) ⟨by linarith,le_rfl⟩ u v).2

theorem mulX_sq (u : X) : ‖mulX p u u‖ ≤ productScale p * ‖u‖^2 := by
  rw [sq,← mul_assoc]
  exact mulX_bound p hh hL _ _

theorem average_sq (u : X) : mulX p u u 0 = ‖lower p 0 u‖^2 := by
  rw [mulX_apply p hh hL,q_zero,Real.one_rpow,one_mul]
  have h := hasSum_product_outer p hh hL u u 0
  have he : ∀ j s, basis p j s * field p u s * basis p 0 s =
      field p u s * basis p j s := fun j s => by rw [basis_zero,mul_one,mul_comm]
  simp only [he,integral_field_basis p hh hL,mul_div_cancel_right₀ _ hL.ne'] at h
  exact h.unique (by simpa only [Real.rpow_zero,one_mul,sq] using
    (hasSum_lower p (s := 0) (by linarith) u))

theorem quadratic_mode (a : ℝ) (u v : X) (e : ℝ) (j : ℕ) :
    mode p (quadratic a).f e (pt u v) j =
      mulX p u u j - v j - a * mulX p v v j := by
  let f := fun w s => field p w s * field p w s * basis p j s
  let g := fun s => field p v s * basis p j s
  have hv := continuous_field p hh hL v
  have hf : ∀ w, IntervalIntegrable (f w) volume (-p.L/2) (p.L/2) :=
    fun w => (((continuous_field p hh hL w).mul (continuous_field p hh hL w)).mul
      (continuous_basis p j)).intervalIntegrable _ _
  have hg : IntervalIntegrable g volume (-p.L/2) (p.L/2) :=
    (hv.mul (continuous_basis p j)).intervalIntegrable _ _
  have he : ∀ s, atField p (quadratic a).f e (pt u v) s * basis p j s =
      f u s - g s - a * f v s := by
    intro s
    change (field p u s ^ 2 - field p v s - a * field p v s ^ 2)*basis p j s = _
    unfold f g
    ring
  unfold mode
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((hf u).sub hg) ((hf v).const_mul a),
    intervalIntegral.integral_sub (hf u) hg, intervalIntegral.integral_const_mul,
    mulX_apply p hh hL,mulX_apply p hh hL]
  have he' : (q p j)^(p.h/2) * ((∫ s in (-p.L/2)..(p.L/2), g s) / p.L) = v j :=
    recover_mode p hh hL v j
  change (q p j)^(p.h/2) * ((_ - _ - a * _) / p.L) = _
  rw [sub_div, sub_div, mul_sub, mul_sub, he',productCoeff,productCoeff]
  unfold f
  ring

/-- For length π the nonzero Neumann eigenvalues start at one. -/
theorem quadratic_elliptic_bound (hπ : p.L = Real.pi) (hf : p.R.f = (quadratic 2).f)
    {u v : X} (h : Elliptic p pde u v) :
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
    have he := h.2.2.2 j
    rw [force,ite_eq_left (show keeps pde j from .inl rfl),hf,quadratic_mode p hh hL] at he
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

end FoldManifolds
