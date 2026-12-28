module
public import Solution.Mixed.LinearBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The observed mixed operator, including its prescribed datum
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def obsCL {p : Data} {i : ℝ} (hi : i ≤ p.h) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := obs p i
      map_add' := fun _ _ => pt_ext (lower_add p hi _ _) (lower_add p hi _ _)
      map_smul' := fun c x => pt_ext (lower_smul hi c x.fst) (lower_smul hi c x.snd) }
    1 (fun _ => (norm_obs_le p hi _).trans_eq (one_mul _).symm)

variable {p : Data} {i e τ t l u x : ℝ} {j : ℕ} {F : Path}

@[simp] theorem obsCL_apply (hi : i ≤ p.h) (y : E) : obsCL hi y = obs p i y := rfl

theorem obs_continuous (hi : i ≤ p.h) : Continuous (obs p i) := (obsCL hi).continuous

theorem obs_smul (hi : i ≤ p.h) (c : ℝ) (y : E) :
    obs p i (c • y) = c • obs p i y := (obsCL hi).map_smul c y

theorem obs_zero (hi : i ≤ p.h) : obs p i 0 = 0 := (obsCL hi).map_zero

theorem obs_selected_comm (hi : i ≤ p.h) (j : ℕ) (y : E) :
    obs p i (selectedSlow j y) = selectedSlow j (obs p i y) := by
  rw [obs_selected hi,selectRows_single]; rfl

theorem response_scale (a k τ x t : ℝ) (f : ℝ → ℝ) :
    a * response k τ x f t = response k τ (a*x) (fun r => a*f r) t := by
  rw [response,response,mul_add,← intervalIntegral.integral_const_mul,mul_left_comm]
  simp only [mul_left_comm a]

theorem obs_linearMixed (hi : i ≤ p.h) (ht : t ∈ Icc l u) (hc : Continuous F)
    (e τ : ℝ) (j : ℕ) (x : ℝ) :
    obs p i (linearMixed p e l u τ j x F t) =
      linearMixed p e l u τ j ((q p j)^((i-p.h)/2)*x) (obs p i ∘ F) t := by
  have hv := (obs_continuous hi).comp hc
  apply pt_ext <;> refine eq_of_coords fun k => ?_
  · simp only [obs,pt_fst,linearMixed_fast p e τ j _ ht hc,
      linearMixed_fast p e τ j _ ht hv,lower_coord p hi,response_scale,Function.comp_apply,mul_zero]
  · rw [obs,pt_snd,lower_coord p hi,linearMixed_slow p e τ j _ ht hc,linearMixed_slow p e τ j _ ht hv]
    by_cases he : k = j
    · subst k
      simp only [↓reduceIte,response_scale,Function.comp_apply,obs,pt_snd,lower_coord p hi]
    · simp only [he,↓reduceIte,response_scale,Function.comp_apply,obs,pt_snd,lower_coord p hi,mul_zero]

theorem obs_mixed_sub {G : Path} (hi : i ≤ p.h) (ht : t ∈ stepInterval p e)
    (hf : Continuous F) (hg : Continuous G) (τ : ℝ) (j : ℕ) (x z : ℝ) :
    obs p i (mixedInverse p e τ j x F t - mixedInverse p e τ j z G t) =
      mixedInverse p e τ j ((q p j)^((i-p.h)/2)*(x-z)) (obs p i ∘ (F-G)) t := by
  rw [mixedInverse,mixedInverse,linearMixed_sub _ _ _ _ _ _ _ _ _ hf hg,
    obs_linearMixed hi ht (hf.sub hg)]; rfl


end FoldManifolds

