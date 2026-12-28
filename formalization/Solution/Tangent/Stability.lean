module
public import Solution.Tangent.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative stability of the full time and label columns
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {A B : Col} {η : ℝ}

theorem Split.best (h : Split A) (w : E) (v : D) :
    ‖w - proj A w‖ ≤ ‖w - A v‖ := by
  have he := h.residual_le (w - A v)
  rw [map_sub, h.range_proj, sub_sub_sub_cancel_right] at he
  exact he

theorem Split.proj_on_normal (h : Split A) (h' : Split B) (hη : 0 ≤ η)
    (hd : ∀ v, ‖A v - B v‖ ≤ η*‖A v‖) (w : E) :
    ‖proj A (w-proj B w)‖ ≤ η * ‖w-proj B w‖ := by
  let x := w - proj B w
  let v := dagger A x
  have he : inner ℝ x (A v - B v) = ‖A v‖^2 := by
    have hp : inner ℝ (x - A v) (A v) = 0 := h.normal x v
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at hp
    rw [inner_sub_right,show inner ℝ x (B v) = 0 from h'.normal _ _,sub_zero]
    exact sub_eq_zero.mp hp
  have hi : ‖A v‖^2 ≤ ‖x‖*(η*‖A v‖) :=
    he.ge.trans ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hd v) (norm_nonneg x))))
  change ‖A v‖ ≤ η * ‖x‖
  rcases (norm_nonneg (A v)).eq_or_lt with h₀|h₀
  · exact h₀.ge.trans (mul_nonneg hη (norm_nonneg _))
  · exact (mul_le_mul_iff_left₀ h₀).mp (by linarith)

theorem Split.gap_bound (h : Split A) (h' : Split B) (hη : 0 ≤ η)
    (hA : ∀ v, ‖A v - B v‖ ≤ η*‖A v‖) (hB : ∀ v, ‖A v - B v‖ ≤ η*‖B v‖) :
    ‖proj A - proj B‖ ≤ η := by
  apply ContinuousLinearMap.opNorm_le_bound _ hη
  intro w
  let x := w - proj B w
  let y := proj B w
  have ha : ‖proj A x‖ ≤ η * ‖x‖ := h.proj_on_normal h' hη hA w
  have hb : ‖y - proj A y‖ ≤ η * ‖y‖ := by
    refine (h.best y (dagger B w)).trans ?_
    rw [norm_sub_rev]
    exact hB _
  have he : (proj A - proj B) w = proj A x + -(y - proj A y) := by
    dsimp only [x,y]
    rw [sub_apply,map_sub]
    abel
  have ho : inner ℝ (proj A x) (-(y - proj A y)) = 0 := by
    rw [inner_neg_right,real_inner_comm, neg_eq_zero]
    exact h.normal y (dagger A x)
  rw [he]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hs : ‖proj A x + -(y - proj A y)‖^2 = ‖proj A x‖^2 + ‖y - proj A y‖^2 := by
    simpa only [sq,norm_neg] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ ho
  rw [hs,mul_pow,← h'.pythagoras w,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2) (pow_le_pow_left₀ (norm_nonneg _) hb 2)

theorem reverse_relative (hη : 0 ≤ η) (hu : η ≤ 1/2)
    (hB : ∀ v, ‖A v - B v‖ ≤ η*‖B v‖) (v : D) : ‖A v - B v‖ ≤ 2*η*‖A v‖ := by
  have h₀ := norm_le_norm_sub_add (B v) (A v)
  rw [norm_sub_rev] at h₀
  have h₁ : ‖B v‖ ≤ 2*‖A v‖ := by
    linarith [hB v,mul_le_mul_of_nonneg_right hu (norm_nonneg (B v))]
  linarith [hB v,mul_le_mul_of_nonneg_left h₁ hη]

theorem Split.relative_gap (h : Split A) (h' : Split B) (hη : 0 ≤ η) (hu : η ≤ 1/2)
    (hB : ∀ v, ‖A v - B v‖ ≤ η*‖B v‖) : ‖proj A - proj B‖ ≤ 2*η :=
  h.gap_bound h' (by positivity) (reverse_relative hη hu hB)
    (fun v => (hB v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

/-- Equation (10.9) with the relative error measured against the second input. -/
theorem Split.relative_inverse (h : Split A) (h' : Split B) (hη : 0 ≤ η) (hu : η ≤ 1/2)
    (hB : ∀ v, ‖A v - B v‖ ≤ η*‖B v‖) :
    ‖dagger A - dagger B‖ ≤ 3*η * ‖dagger A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have he : (dagger A - dagger B) w = dagger A
      ((proj A-proj B) w - (A (dagger B w) - B (dagger B w))) := by
    rw [sub_apply,sub_apply]
    change _ = dagger A (_ - proj B w - (_ - proj B w))
    rw [sub_sub_sub_cancel_right,map_sub,h.left]
    exact congrArg (· - dagger B w) (h.left _).symm
  rw [he]
  have hb := (hB (dagger B w)).trans (mul_le_mul_of_nonneg_left (h'.proj_le w) hη)
  have ha := (proj A - proj B).le_of_opNorm_le (h.relative_gap h' hη hu hB) w
  refine ((dagger A).le_opNorm _).trans ?_
  calc
    _ ≤ ‖dagger A‖ * (2*η*‖w‖ + η*‖w‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ha hb)) (norm_nonneg _)
    _ = _ := by ring

end FoldManifolds
