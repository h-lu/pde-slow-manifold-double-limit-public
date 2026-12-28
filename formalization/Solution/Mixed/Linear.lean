module
public import Solution.Mixed.KernelBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear mixed solution with an interior datum on the distinguished slow row
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {e l u τ t x : ℝ} {j : ℕ} {F : Path}

def farFast (p : Data) (e : ℝ) (j : ℕ) (k : ℕ) := ¬CloseFast p e j k
def farSlow (j k : ℕ) := k ≠ j

def linearMixed (p : Data) (e l u τ : ℝ) (j : ℕ) (x : ℝ) (F : Path) : Path := fun t =>
  let a := green (fastGap p e j) l u (fastCL ∘ F) t
  let b := green (slowGap p e j) l u (slowCL ∘ F) t
  let v := x + ∫ r in τ..t, (F r).snd j
  pt a (selectRows (farSlow j) b + v • axis j)

theorem linearMixed_continuous (p : Data) (e l u τ : ℝ) (j : ℕ) (x : ℝ) (hc : Continuous F) :
    Continuous (linearMixed p e l u τ j x F) := by
  have ha := green_continuous (fastGap p e j) l u (fastCL.continuous.comp hc)
  have hb := (selectRows (farSlow j)).continuous.comp
    (green_continuous (slowGap p e j) l u (slowCL.continuous.comp hc))
  have hv : Continuous (fun t => ∫ r in τ..t, (F r).snd j) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun _ r => (F r).snd j)
      ((slowRow j).continuous.comp (hc.comp continuous_snd)) continuous_id'
  exact pt_continuous ha (hb.add ((continuous_const.add hv).smul continuous_const))

theorem linearMixed_fast (p : Data) (e τ : ℝ) (j : ℕ) (x : ℝ)
    (ht : t ∈ Icc l u) (hc : Continuous F) (k : ℕ) :
    (linearMixed p e l u τ j x F t).fst k =
      response (fastGap p e j k) (edge l u (fastGap p e j k)) 0 (fun r => (F r).fst k) t :=
  green_apply _ ht (fastCL.continuous.comp hc) _

theorem linearMixed_slow (p : Data) (e τ : ℝ) (j : ℕ) (x : ℝ)
    (ht : t ∈ Icc l u) (hc : Continuous F) (k : ℕ) :
    (linearMixed p e l u τ j x F t).snd k =
      if k = j then response 0 τ x (fun r => (F r).snd k) t
      else response (slowGap p e j k) (edge l u (slowGap p e j k)) 0
        (fun r => (F r).snd k) t := by
  simp only [linearMixed,pt_snd,lp.coeFn_add,Pi.add_apply,selectRows_apply,farSlow,
    green_apply _ ht (slowCL.continuous.comp hc),lp.coeFn_smul,Pi.smul_apply,
    axis_apply,smul_eq_mul]
  by_cases he : k = j
  · subst k; simp [response]
  · simp [he]; rfl

theorem linearMixed_at (p : Data) (e τ : ℝ) (j : ℕ) (x : ℝ)
    (ht : t ∈ Icc l u) (hc : Continuous F) :
    (linearMixed p e l u τ j x F t).snd j = response 0 τ x (fun r => (F r).snd j) t := by
  rw [linearMixed_slow p e τ j x ht hc,ite_eq_left rfl]

theorem linearMixed_far_slow (p : Data) (e l u τ : ℝ) (j : ℕ) (x : ℝ) (F : Path) (t : ℝ) :
    selectRows (farSlow j) (linearMixed p e l u τ j x F t).snd =
      selectRows (farSlow j) (green (slowGap p e j) l u (slowCL ∘ F) t) := by
  refine eq_of_coords fun k => ?_
  rw [selectRows_apply,selectRows_apply]
  split
  next hk =>
    change k ≠ j at hk
    simp only [linearMixed,pt_snd,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,selectRows_apply,farSlow,hk,ne_eq,not_false_eq_true,axis_apply,↓reduceIte,
      mul_zero,add_zero]
  next => rfl

theorem linearMixed_sub {G : Path} (p : Data) (e τ : ℝ) (j : ℕ) (x y : ℝ)
    (l u t : ℝ) (hf : Continuous F) (hg : Continuous G) :
    linearMixed p e l u τ j x F t - linearMixed p e l u τ j y G t =
      linearMixed p e l u τ j (x-y) (F-G) t := by
  have h₁ := green_sub (fastGap p e j) l u (fastCL.continuous.comp hf)
    (fastCL.continuous.comp hg) t
  have h₂ := green_sub (slowGap p e j) l u (slowCL.continuous.comp hf)
    (slowCL.continuous.comp hg) t
  apply pt_ext
  · simpa only [fast_sub,linearMixed,pt_fst,Function.comp_def,Pi.sub_apply,map_sub] using! h₁
  · simp only [slow_sub,linearMixed,pt_snd,Function.comp_def,Pi.sub_apply,map_sub,
      lp.coeFn_sub]
    rw [add_sub_add_comm,← map_sub]
    have hI := intervalIntegral.integral_sub
      (f := fun r => (F r).snd j) (g := fun r => (G r).snd j)
      (((slowRow j).continuous.comp hf).intervalIntegrable (μ := volume) τ t)
      (((slowRow j).continuous.comp hg).intervalIntegrable (μ := volume) τ t)
    simp only [Function.comp_def] at h₂
    rw [h₂,hI,← sub_smul,add_sub_add_comm]
    rfl


end FoldManifolds
