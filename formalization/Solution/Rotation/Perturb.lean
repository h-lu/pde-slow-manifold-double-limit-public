module
public import Solution.Rotation.Choice
public import Solution.LiftBounds.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transporting the lower estimates through relative changes of both full operators
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {A B P P' Q Q' : Col} {L : E →L[ℝ] ℝ} {V : E} {v w : D}
  {x y : E} {η δ σ a b c C K d r s u m τ χ : ℝ}

theorem Beside.split_base (h : Beside η P' P) (hp : Split P') (he : η ≤ 1) : Split P := by
  refine split_of_bound (by positivity : 0 ≤ ‖dagger P'‖*2) fun v => ?_
  rw [mul_assoc]
  have hi : ‖P' v‖ ≤ 2*‖P v‖ := by
    linarith only [norm_le_norm_sub_add (P' v) (P v),h v,
      mul_le_mul_of_nonneg_right he (norm_nonneg (P v))]
  exact (hp.dagger_lower v).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))

theorem Beside.gap_transfer (h : Beside η P' P) (hq : Beside η Q' Q)
    (hp' : Split P') (hq' : Split Q') (he : η ∈ Icc 0 (1/2)) :
    score P Q .gap ≤ score P' Q' .gap + 4*η := by
  have hp := h.split_base hp' (by linarith [he.2])
  have hq₀ := hq.split_base hq' (by linarith [he.2])
  have ht := hp'.relative_gap hp he.1 he.2 h
  rw [norm_sub_rev] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (proj P') _).trans
    ((add_le_add ht ((norm_sub_le_norm_sub_add_norm_sub _ (proj Q') _).trans
      (add_le_add_right (hq'.relative_gap hq₀ he.1 he.2 hq) _))).trans_eq (by
        simp only [score]; ring))

theorem Beside.left_error (h : Beside η P' P) (hp' : Split P')
    (he : η ∈ Icc 0 (1/6)) :
    ‖dagger P'-dagger P‖ ≤ 6*η*‖dagger P‖ ∧ ‖dagger P'‖ ≤ 2*‖dagger P‖ := by
  have hp := h.split_base hp' (by linarith [he.2])
  have hi := hp'.relative_inverse hp he.1 (by linarith [he.2]) h
  have hh : ‖dagger P'‖ ≤ 2*‖dagger P‖ := by
    linarith only [hi,norm_le_norm_sub_add (dagger P') (dagger P),
      mul_le_mul_of_nonneg_right he.2 (norm_nonneg (dagger P'))]
  exact ⟨hi.trans (by linarith only [mul_le_mul_of_nonneg_left hh he.1]),hh⟩

theorem Beside.relative_transfer (h : Beside η P' P) (hq : Beside η Q' Q)
    (hp' : Split P') (hq' : Split Q') (he : η ∈ Icc 0 (1/6)) :
    score P Q .relative ≤ 2*score P' Q' .relative + 12*η := by
  let m := max ‖dagger P‖ ‖dagger Q‖
  let m' := max ‖dagger P'‖ ‖dagger Q'‖
  have hp := h.split_base hp' (by linarith [he.2])
  have hm : 0 < m := hp.inverse_pos.trans_le (le_max_left _ _)
  have hm' : 0 < m' := hp'.inverse_pos.trans_le (le_max_left _ _)
  obtain ⟨h₁,h₂⟩ := h.left_error hp' he
  obtain ⟨h₃,h₄⟩ := hq.left_error hq' he
  have ht : m' ≤ 2*m := max_le (h₂.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
    (h₄.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  have hδ : 0 ≤ 6*η := mul_nonneg (by norm_num) he.1
  have hv : ‖dagger P'-dagger Q'‖ ≤ score P' Q' .relative * (2*m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (score_nonneg _ _ _))
    exact (div_mul_cancel₀ _ hm'.ne').symm.le
  rw [norm_sub_rev] at h₁
  change ‖dagger P-dagger Q‖/m ≤ _
  rw [div_le_iff₀ hm]
  linarith only [h₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ ‖dagger Q‖) hδ),
    h₃.trans (mul_le_mul_of_nonneg_left (le_max_right ‖dagger P‖ _) hδ),hv,
    norm_sub_le_norm_sub_add_norm_sub (dagger P) (dagger P') (dagger Q),
    norm_sub_le_norm_sub_add_norm_sub (dagger P') (dagger Q') (dagger Q)]

end FoldManifolds

