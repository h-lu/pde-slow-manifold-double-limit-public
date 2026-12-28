module
public import Solution.Fold.Minimum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The quadratic factor, including its value on the fold
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem weighted_constant_integral (c : ℝ) : (∫ t in (0:ℝ)..1, (1-t)*c) = c/2 := by
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id,smul_eq_mul]
  ring

variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace FoldPlan
variable (h : FoldPlan d) {a a' t t' : ℝ} {z z' : W} {n : ℕ}

variable {s s' : ℝ}

def bending (n : ℕ) (z : W) (s t : ℝ) :=
  (1-t)*horizontal (horizontal (d.B n)) (par (h.af n z-t*s) z)

def quotient (n : ℕ) (z : W) (s : ℝ) := ∫ t in (0:ℝ)..1, h.bending n z s t

theorem between (hz : ‖z‖ < h.rad) (hs : |h.af n z-s| < d.A) (ht : t ∈ Icc (0:ℝ) 1) :
    |h.af n z-t*s| < d.A := by
  have hh := (convex_Ioo (-d.A) d.A).add_smul_sub_mem
    (abs_lt.mp (h.minimizer n hz).1) (abs_lt.mp hs) ht
  rw [smul_eq_mul,show h.af n z+t*(h.af n z-s-h.af n z) = h.af n z-t*s by ring] at hh
  exact abs_lt.mpr hh

theorem integrable_bending (hz : ‖z‖ < h.rad) (hs : |h.af n z-s| < d.A) :
    IntervalIntegrable (h.bending n z s) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hc : Continuous (fun t => par (h.af n z - t*s) z) :=
    continuous_iff_continuousAt.mpr (fun t =>
      ((par_hasDerivAt _ z).continuousAt.comp (f := fun t => h.af n z - t*s)
        (by fun_prop)))
  exact (continuous_const.sub continuous_id').continuousOn.mul
    ((h.jets n).horizontal.horizontal.cont.comp hc.continuousOn
      (fun _ ht => h.inside (h.between hz hs ht) hz))

theorem factorization (hz : ‖z‖ < h.rad) (hs : |h.af n z-s| < d.A) :
    d.B n (par (h.af n z-s) z) - h.level n z = s^2*h.quotient n z s := by
  let f (t : ℝ) := d.B n (par (h.af n z-t*s) z)
  let g (t : ℝ) := horizontal (d.B n) (par (h.af n z-t*s) z)
  let H (t : ℝ) := f t - (1-t)*s*g t
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt H (s^2*h.bending n z s t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hx := h.inside (h.between hz hs ht) hz
    have ht' := ((hasDerivAt_id' t).mul_const s).const_sub (h.af n z)
    have h₁ := (horizontal_deriv (h.jets n) hx).comp t ht'
    have h₂ := (horizontal_deriv (h.jets n).horizontal hx).comp t ht'
    convert h₁.fun_sub ((((hasDerivAt_id' t).const_sub 1).mul_const s).fun_mul h₂) using 1
    · rfl
    · simp only [bending,Function.comp_apply]; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((h.integrable_bending hz hs).const_mul _)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa only [H,f,g,one_mul,zero_mul,sub_zero,sub_self,mul_zero,(h.minimizer n hz).2,
    quotient,level] using hi.symm

end FoldPlan

end FoldManifolds
