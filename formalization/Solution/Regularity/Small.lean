module
public import Solution.Regularity.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smallness of the fluctuations of the velocity at fixed positive age
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z : Path} {w : E}

def capRows (p : Data) (C r : ℝ) : X :=
  pack fun j => min |r| (C * firstWeights p j)

theorem capRows_apply (hL : 0 < p.L) (hC : 0 ≤ C) (r : ℝ) (j : ℕ) :
    capRows p C r j = min |r| (C*firstWeights p j) := by
  refine pack_apply ((lp.memℓp (C • firstWeights p)).mono' (fun j => ?_)) _
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs]
  rw [abs_of_nonneg (le_min (abs_nonneg _) (mul_nonneg hC (firstWeights_pos hL _).le))]
  exact (min_le_right _ _).trans (le_abs_self _)

theorem capRows_zero (hL : 0 < p.L) (hC : 0 ≤ C) :
    Tendsto (capRows p C) (𝓝 0) (𝓝 0) := by
  have hj (j : ℕ) := mul_nonneg hC (firstWeights_pos hL j).le
  refine tendsto_dominated_rows (B := C • firstWeights p) (Eventually.of_forall fun r j => ?_)
    (fun j => ?_) (fun j => ?_)
  · rw [capRows_apply hL hC,abs_of_nonneg (le_min (abs_nonneg _) (hj _))]
    exact min_le_right _ _
  · simpa only [lp.coeFn_zero,Pi.zero_apply,abs_zero,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
      using hj j
  · simp only [capRows_apply hL hC,lp.coeFn_zero,Pi.zero_apply]
    simpa only [abs_zero,min_eq_left (hj _)] using
      (continuous_abs.continuousAt.tendsto (x := (0:ℝ))).min
        (tendsto_const_nhds (x := C*firstWeights p j))

theorem RowSmooth.first (hL : 0 < p.L) (h : RowSmooth p D₀ x) (j : ℕ) :
    |x j| ≤ D₀ * firstWeights p j := by
  have hp := (mul_nonneg (q_pos p j).le (abs_nonneg _)).trans (h j)
  have hx : |x j| ≤ D₀/q p j := (le_div_iff₀ (q_pos p j)).mpr (by rw [mul_comm]; exact h j)
  rw [div_eq_mul_inv] at hx
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ hp)
  rw [firstWeights_apply hL,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_q _ _) (by norm_num)

namespace Diffusion
variable (h : Diffusion (fun j => e*μ p j) τ u f g)
include h

theorem time_rows (hL : 0 < p.L) (ha : 0 < a) (he : 0 < e) (ht : t ∈ Icc τ u)
    (hs : a ≤ e*(t-τ)) (hx : |f τ j| ≤ D₀) (h₁ : 0 ≤ D₁)
    (hg : ∀ r ∈ Icc τ t, |g r j| ≤ e*D₁) :
    |-(e*μ p j)*f t j+g t j| ≤ e*(D₀/a+2*D₁) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg (mul_nonneg he.le (μ_nonneg _ _)),mul_assoc]
  linarith only [hg t (right_mem_Icc.mpr ht.1),mul_le_mul_of_nonneg_left
    (h.row_age hL ha he ht hs hx h₁ hg) he.le]

theorem cap (hL : 0 < p.L) (ha : 0 < a) (he : 0 < e) (ht : t ∈ Icc τ u)
    (hs : a ≤ e*(t-τ)) (h₀ : 0 ≤ D₀) (h₁ : 0 ≤ D₁) (hx : RowSmooth p D₀ (f τ))
    (hg : ∀ r ∈ Icc τ t, ∀ j, |g r j| ≤ e*(D₁*firstWeights p j))
    (hr : 0 ≤ R) (hv : ‖f τ‖ ≤ R) (hw : ∀ r ∈ Icc τ t, ‖g r‖ ≤ e*R) (j : ℕ) :
    |-(e*μ p j)*f t j+g t j| ≤ (e • capRows p (D₀/a+2*D₁) (R/a+2*R)) j := by
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,capRows_apply hL (by positivity),
    abs_of_nonneg (show 0 ≤ R/a+2*R by positivity),mul_min_of_nonneg _ _ he.le]
  refine le_min (h.time_rows hL ha he ht hs ((coord_le _ _).trans hv) hr
    (fun _ hi => (coord_le _ _).trans (hw _ hi))) ?_
  exact (h.time_rows hL ha he ht hs (hx.first hL j)
    (mul_nonneg h₁ (firstWeights_pos hL _).le) (fun _ hi => hg _ hi _)).trans_eq (by ring)

end Diffusion

end FoldManifolds
