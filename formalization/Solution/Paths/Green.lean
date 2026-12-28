module
public import Solution.Paths.Primitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded linear Green operator for an observation anchored at time zero
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H D τ t a : ℝ}
  {Z Y F G : Path} {v w : StepPath p e}

theorem green_span {f : ℝ → X} {s u A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ r, ‖f r‖ ≤ A) (ht : t ∈ Icc s u) (d : ℕ → ℝ) :
    ‖green d s u f t‖ ≤ 2*(A*(u-s)) := by
  have hp (τ : ℝ) (hτ : τ ∈ Icc s u) (R : ℕ → Prop) :
      ‖greenPart d R τ f t‖ ≤ A*(u-s) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := A) (fun x _ => ?_)).trans (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [ht.1,hτ.2],by linarith [ht.2,hτ.1]⟩) ha)
    exact (diagonal_norm_le (directedFactor_le d R _) _).trans (by rw [one_mul]; exact hb _)
  rw [green,Pi.add_apply,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hp _ (left_mem_Icc.mpr (ht.1.trans ht.2)) _)
    (hp _ (right_mem_Icc.mpr (ht.1.trans ht.2)) _))

variable (hs : past p e ≤ last p e) (j : ℕ)

def pathGreen (z : ℝ × StepPath p e) : StepPath p e :=
  ⟨fun t => mixedInverse p e 0 j z.1 (extendPath hs z.2) t.val,
    (linearMixed_continuous _ _ _ _ _ _ _ (extendPath_continuous hs z.2)).comp
      continuous_subtype_val⟩

theorem pathGreen_sub (z z' : ℝ × StepPath p e) :
    pathGreen hs j z - pathGreen hs j z' = pathGreen hs j (z-z') := by
  refine ContinuousMap.ext fun t => ?_
  exact linearMixed_sub p e 0 j z.1 z'.1 _ _ _ (extendPath_continuous hs z.2)
    (extendPath_continuous hs z'.2)

theorem pathGreen_smul (r : ℝ) (z : ℝ × StepPath p e) :
    pathGreen hs j (r • z) = r • pathGreen hs j z := by
  let f := extendPath hs z.2
  have hc := extendPath_continuous hs z.2
  have hd : Continuous (r • f) := continuous_const.smul hc
  refine ContinuousMap.ext fun t => ?_
  change mixedInverse p e 0 j (r*z.1) (r • f) t.val = r • mixedInverse p e 0 j z.1 f t.val
  apply pt_ext <;> refine eq_of_coords fun k => ?_
  · rw [mixedInverse,mixedInverse,WithLp.smul_fst,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      linearMixed_fast _ _ _ _ _ t.property hd,linearMixed_fast _ _ _ _ _ t.property hc,
      response_scale,mul_zero]
    rfl
  · rw [mixedInverse,mixedInverse,WithLp.smul_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      linearMixed_slow _ _ _ _ _ t.property hd,linearMixed_slow _ _ _ _ _ t.property hc]
    split <;> rw [response_scale] <;> simp only [mul_zero] <;> rfl

theorem pathGreen_norm (h₀ : 0 ∈ stepInterval p e) (z : ℝ × StepPath p e) :
    ‖pathGreen hs j z‖ ≤ (1+5*timeSpan p e)*‖z‖ := by
  have ht₀ : 0 ≤ timeSpan p e := sub_nonneg.mpr hs
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let f := extendPath hs z.2
  have hb (r) : ‖f r‖ ≤ ‖z‖ := (z.2.norm_coe_le_norm _).trans (norm_snd_le z)
  have hu := green_span (f := fastCL ∘ f) (norm_nonneg z)
    (fun r => (WithLp.norm_fst_le _ _).trans (hb r)) t.property (fastGap p e j)
  have hv := green_span (f := slowCL ∘ f) (norm_nonneg z)
    (fun r => (WithLp.norm_snd_le _ _).trans (hb r)) t.property (slowGap p e j)
  have hi : ‖∫ r in 0..t.val, (f r).snd j‖ ≤ ‖z‖*(last p e-past p e) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖z‖) (fun x _ => ?_)).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr
        ⟨by linarith [t.property.1,h₀.2],by linarith [t.property.2,h₀.1]⟩) (norm_nonneg _))
    exact (readSlow_norm hs j z.2 _).trans (norm_snd_le z)
  change ‖linearMixed p e (past p e) (last p e) 0 j z.1 f t.val‖ ≤ _
  unfold linearMixed
  dsimp only
  refine (norm_pt_le _ _).trans ((add_le_add hu ((norm_add_le _ _).trans (add_le_add
    ((selectRows_norm _ _).trans hv) (show _ ≤ ‖z‖+‖z‖*(last p e-past p e) from ?_)))).trans ?_)
  · rw [norm_smul,norm_axis,mul_one]
    exact (norm_add_le _ _).trans (add_le_add (norm_fst_le z) hi)
  · unfold timeSpan; exact le_of_eq (by ring)

def greenCL (h₀ : 0 ∈ stepInterval p e) : ℝ × StepPath p e →L[ℝ] StepPath p e := by
  let F : ℝ × StepPath p e →ₗ[ℝ] StepPath p e :=
    { toFun := pathGreen hs j
      map_add' := fun a b => by
        have hx := pathGreen_sub hs j (a+b) b
        rw [add_sub_cancel_right,sub_eq_iff_eq_add] at hx
        exact hx
      map_smul' := pathGreen_smul hs j }
  exact F.mkContinuous (1+5*timeSpan p e) (pathGreen_norm hs j h₀)

end FoldManifolds
