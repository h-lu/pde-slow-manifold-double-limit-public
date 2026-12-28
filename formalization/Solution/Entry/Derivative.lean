module
public import Solution.Entry.Loss
public import Solution.Elliptic.Stability
public import Solution.History.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivative control of the elliptic entrance error by interpolation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

theorem derivative_interpolation {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : V} {u : V → Y} {A : V → V →L[ℝ] Y}
    (he : 0 < e) (he' : e ≤ r) (hx : ‖x‖ < r) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (ha : ∀ y, ‖y‖ < 2*r → HasFDerivAt u (A y) y)
    (hl : ∀ y, ‖y‖ < 2*r → ‖A y-A x‖ ≤ M*‖y-x‖)
    (hb : ∀ y, ‖y‖ < 2*r → ‖u y‖ ≤ C*e^2) :
    ‖A x‖ ≤ (2*C+M)*e := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + e • v
  have heq : y - x = e • v := add_sub_cancel_left x _
  have hx' : ‖x‖ < 2*r := by linarith
  have hy : ‖y‖ < 2*r := (norm_add_le x (e • v)).trans_lt (by
    rw [norm_smul,Real.norm_of_nonneg he.le,hv]; linarith)
  have ht := quadratic_remainder (convex_ball (0 : V) (2*r))
    (mem_ball_zero_iff.mpr hx') (mem_ball_zero_iff.mpr hy) hm
    (fun z hz => ha z (mem_ball_zero_iff.mp hz)) (fun z hz => hl z (mem_ball_zero_iff.mp hz))
  rw [heq,norm_smul,Real.norm_of_nonneg he.le,hv,mul_one,map_smul] at ht
  have hi := norm_sub_le (u y-u x) (u y-u x-e • A x v)
  rw [sub_sub_cancel,norm_smul,Real.norm_of_nonneg he.le] at hi
  apply le_of_mul_le_mul_left _ he
  linarith [hi,norm_sub_le (u y) (u x),hb y hy,hb x hx']

def rootCurvature (p : Data) (M : ℝ) := M/rootGap p * (rootLip p+1)^2
def highConstant (p : Data) := (rootLip p + rootFluxLip p)*lengthFactor p*(2*p.r)

theorem norm_clipCL_le (n : ℕ) : ‖clipCL n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]; exact norm_clip_le _ _

theorem norm_preclip_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : W →L[ℝ] Y) (n : ℕ) : ‖A.comp (clipCL n)‖ ≤ ‖A‖ :=
  (A.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_clipCL_le n))

namespace RootStability
variable (h : RootStability p δ M)
include h

theorem curvature : 0 ≤ rootCurvature p M :=
  mul_nonneg (div_nonneg h.nn h.gap.le) (sq_nonneg _)

theorem high_pos : 0 < highConstant p := by
  have hl := h.lip
  have hf := h.flux_pos
  have hh := lengthFactor_pos p
  have hr := h.radius
  unfold highConstant
  positivity

theorem high_derivative (hg : EntranceData p n k) (hw : ‖w‖ < p.r)
    (he : 0 < e) (he' : e ≤ p.r) (hj : (J p e:ℝ)⁻¹ ≤ e^2) :
    ‖fderiv ℝ (baseLift p n k) w -
      (fderiv ℝ (baseLift p n k) (low p e w)).comp (clipCL (J p e))‖ ≤
      (2*highConstant p+2*rootCurvature p M)*e := by
  let A := fderiv ℝ (baseLift p n k)
  have hw' : ‖w‖ < 2*p.r := by linarith
  have hc := h.curvature
  have ht : ∀ y : W, ‖y‖ < 2*p.r → ‖low p e y‖ < 2*p.r :=
    fun y hy => (norm_clip_le _ _).trans_lt hy
  refine derivative_interpolation (u := fun y => baseLift p n k y - baseLift p n k (low p e y))
    (A := fun y => A y - (A (low p e y)).comp (clipCL (J p e)))
    he he' hw h.high_pos.le (mul_nonneg (by norm_num) hc) ?_ ?_ ?_
  · intro y hy
    exact ((baseLift_smooth hg hy).differentiableAt one_ne_zero).hasFDerivAt.sub
      (((baseLift_smooth hg (ht y hy)).differentiableAt one_ne_zero).hasFDerivAt.comp y
        (clipCL (J p e)).hasFDerivAt)
  · intro y hy
    rw [sub_sub_sub_comm,← ContinuousLinearMap.sub_comp]
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul,add_mul]
    refine add_le_add (h.derivative_lip hg hy hw') ((norm_preclip_le _ _).trans ?_)
    refine (h.derivative_lip hg (ht y hy) (ht w hw')).trans ?_
    apply mul_le_mul_of_nonneg_left _ hc
    rw [low,← clip_sub]; exact norm_clip_le _ _
  · intro y hy
    refine (h.high_loss hg hy e).trans (mul_le_mul ?_ hj (by positivity) h.high_pos.le)
    exact mul_le_mul_of_nonneg_left hy.le (mul_nonneg
      (add_nonneg (zero_le_one.trans h.lip) h.flux_pos.le) (lengthFactor_pos p).le)

end RootStability


end FoldManifolds
