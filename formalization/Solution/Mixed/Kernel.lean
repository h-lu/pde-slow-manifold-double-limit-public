module
public import Solution.Mixed.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed Green operators on the two spectral half-spaces
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def directedFactor (d : ℕ → ℝ) (S : ℕ → Prop) (t : ℝ) (k : ℕ) :=
  if S k then Real.exp (-|d k| * |t|) else 0

theorem directedFactor_le (d : ℕ → ℝ) (S : ℕ → Prop) (t : ℝ) (k : ℕ) :
    |directedFactor d S t k| ≤ 1 := by
  unfold directedFactor
  split
  · rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_mul,neg_nonpos]
    positivity
  · norm_num

def directed (d : ℕ → ℝ) (S : ℕ → Prop) (t : ℝ) := diagonalCL (directedFactor_le d S t)

theorem directed_apply (d : ℕ → ℝ) (S : ℕ → Prop) (t : ℝ) (x : X) (k : ℕ) :
    directed d S t x k = if S k then Real.exp (-|d k| * |t|)*x k else 0 := by
  change diagonal (directedFactor d S t) x k = _
  rw [diagonal_apply (directedFactor_le d S t),directedFactor]
  split <;> simp

theorem directed_continuous (d : ℕ → ℝ) (S : ℕ → Prop) :
    Continuous (fun z : ℝ × X => directed d S z.1 z.2) := by
  refine continuous_diagonal (directedFactor_le d S) (fun j => ?_)
  by_cases h : S j <;> simp only [directedFactor,h,↓reduceIte] <;> fun_prop

theorem directed_integrable (d : ℕ → ℝ) (S : ℕ → Prop) (τ t : ℝ) {F : ℝ → X}
    (hc : Continuous F) :
    IntervalIntegrable (fun r => directed d S (t-r) (F r)) volume τ t :=
  ((directed_continuous d S).comp (f := fun r => (t-r,F r))
    ((continuous_const.sub continuous_id').prodMk hc)).intervalIntegrable _ _

def greenPart (d : ℕ → ℝ) (S : ℕ → Prop) (τ : ℝ) (F : ℝ → X) (t : ℝ) :=
  ∫ r in τ..t, directed d S (t-r) (F r)

theorem greenPart_continuous (d : ℕ → ℝ) (S : ℕ → Prop) (τ : ℝ) {F : ℝ → X}
    (hc : Continuous F) : Continuous (greenPart d S τ F) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t r => directed d S (t-r) (F r))
    ((directed_continuous d S).comp (f := fun z : ℝ × ℝ => (z.1-z.2,F z.2))
      ((continuous_fst.sub continuous_snd).prodMk (hc.comp continuous_snd))) continuous_id'

def green (d : ℕ → ℝ) (l u : ℝ) (F : ℝ → X) :=
  greenPart d (fun k => 0 ≤ d k) l F + greenPart d (fun k => ¬0 ≤ d k) u F

theorem green_continuous (d : ℕ → ℝ) (l u : ℝ) {F : ℝ → X} (hc : Continuous F) :
    Continuous (green d l u F) :=
  (greenPart_continuous _ _ _ hc).add (greenPart_continuous _ _ _ hc)

variable {l u t τ : ℝ} {F G : ℝ → X}

theorem greenPart_apply (d : ℕ → ℝ) (S : ℕ → Prop) (τ t : ℝ) (hc : Continuous F) (k : ℕ) :
    greenPart d S τ F t k = if S k then
      ∫ r in τ..t, Real.exp (-|d k| * |t-r|) * F r k else 0 := by
  change coeffCL k (greenPart d S τ F t) = _
  rw [greenPart,← (coeffCL k).intervalIntegral_comp_comm (directed_integrable _ _ _ _ hc)]
  by_cases h : S k <;> simp only [coeffCL_apply,directed_apply,h,↓reduceIte,intervalIntegral.integral_zero]

theorem green_apply (d : ℕ → ℝ) (ht : t ∈ Icc l u) (hc : Continuous F) (k : ℕ) :
    green d l u F t k = response (d k) (edge l u (d k)) 0 (fun r => F r k) t := by
  simp only [green,Pi.add_apply,lp.coeFn_add,greenPart_apply _ _ _ _ hc,response,mul_zero,zero_add]
  by_cases hk : 0 ≤ d k
  · simp only [hk,edge,↓reduceIte,not_true_eq_false,add_zero]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro r hr
    dsimp
    rw [abs_of_nonneg hk,abs_of_nonneg (sub_nonneg.mpr hr.2)]
  · simp only [hk,edge,↓reduceIte,not_false_eq_true,zero_add]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge ht.2]
    intro r hr
    dsimp
    rw [abs_of_nonpos (le_of_not_ge hk),abs_of_nonpos (sub_nonpos.mpr hr.1),neg_neg,mul_neg,neg_mul]

theorem green_sub (d : ℕ → ℝ) (l u : ℝ) (hf : Continuous F) (hg : Continuous G) (t : ℝ) :
    green d l u F t - green d l u G t = green d l u (F-G) t := by
  have h (S : ℕ → Prop) (τ : ℝ) :
      greenPart d S τ F t - greenPart d S τ G t = greenPart d S τ (F-G) t := by
    rw [greenPart,greenPart,greenPart,← intervalIntegral.integral_sub
      (directed_integrable d S τ t hf) (directed_integrable d S τ t hg)]
    simp only [Pi.sub_apply,map_sub]
  rw [green,green,green,Pi.add_apply,Pi.add_apply,Pi.add_apply,← h,← h]
  abel


end FoldManifolds
