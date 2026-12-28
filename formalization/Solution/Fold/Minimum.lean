module
public import Solution.Fold.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic displacement and uniform Lipschitz estimates for the fold
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace FoldPlan
variable (h : FoldPlan d) {a a' t t' : ℝ} {z z' : W} {n : ℕ}

def af (_ : FoldPlan d) (n : ℕ) (z : W) :=
  Classical.epsilon fun a => |a| < d.A ∧ horizontal (d.B n) (par a z) = 0

def level (n : ℕ) (z : W) := d.B n (par (h.af n z) z)

theorem minimizer (n : ℕ) (hz : ‖z‖ < h.rad) :
    |h.af n z| < d.A ∧ horizontal (d.B n) (par (h.af n z) z) = 0 :=
  Classical.epsilon_spec (h.minimum_exists n hz)

theorem separating (n : ℕ) (hz : ‖z‖ < h.rad) (ha : |a| < d.A) (ha' : |a'| < d.A) :
    h.c*|a-a'| ≤ |horizontal (d.B n) (par a z)-horizontal (d.B n) (par a' z)| := by
  rcases le_total a' a with hle|hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (h.slope_increase n hz ha' ha hle).trans (le_abs_self _)
  · rw [abs_sub_comm a,abs_sub_comm (horizontal _ _),abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (h.slope_increase n hz ha ha' hle).trans (le_abs_self _)

theorem minimizer_unique (hz : ‖z‖ < h.rad) (ha : |a| < d.A)
    (he : horizontal (d.B n) (par a z) = 0) : a = h.af n z := by
  have hh := h.separating n hz ha (h.minimizer n hz).1
  rw [he,(h.minimizer n hz).2,sub_self,abs_zero] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hh h.cpos))

theorem af_control (n : ℕ) (hz : ‖z‖ < h.rad) : h.c*|h.af n z| ≤ h.C*‖z‖^2 := by
  have hh := h.separating n hz (h.minimizer n hz).1 (show |(0:ℝ)| < d.A by simpa using d.apos)
  rw [sub_zero,(h.minimizer n hz).2,zero_sub,abs_neg] at hh
  exact hh.trans (h.anchor n z hz)

theorem af_small (n : ℕ) (hz : ‖z‖ < h.rad) : |h.af n z| < d.A/4 := by
  apply lt_of_mul_lt_mul_left _ h.cpos.le
  exact (h.af_control n hz).trans_lt
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le 2) h.pos.le).trans_lt h.small)

theorem af_sq (n : ℕ) (hz : ‖z‖ < h.rad) : |h.af n z| ≤ (h.C/h.c)*‖z‖^2 := by
  rw [div_mul_eq_mul_div,le_div_iff₀ h.cpos,mul_comm]
  exact h.af_control n hz

theorem af_lipschitz (n : ℕ) (hz : ‖z‖ < h.rad) (hz' : ‖z'‖ < h.rad) :
    |h.af n z - h.af n z'| ≤ (h.C/h.c)*‖z-z'‖ := by
  have ha := (h.minimizer n hz).1
  have ha' := (h.minimizer n hz').1
  have hh := h.separating n hz' ha ha'
  rw [(h.minimizer n hz').2,sub_zero] at hh
  have he := (h.jets n).horizontal.diff (meanDomain_convex _ _)
    (h.inside ha hz') (h.inside ha hz)
  rw [(h.minimizer n hz).2,zero_sub,norm_neg,Real.norm_eq_abs,
    par_sub,sub_self,par_norm] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ h.cpos,mul_comm]
  exact hh.trans he

def foldBound := h.C/h.c + (h.C*(h.C/h.c)+h.C)

theorem foldBound_pos : 0 < h.foldBound := by
  have hc := h.cpos
  have hC := h.pos
  unfold foldBound; positivity

theorem displacement (n : ℕ) (hz : ‖z‖ < h.rad) :
    |h.af n z| + |h.level n z| ≤ h.foldBound * ‖z‖^2 := by
  have h₀ : |(0:ℝ)| < d.A := by simpa using d.apos
  have hh := (h.jets n).diff (meanDomain_convex _ _)
    (h.inside h₀ hz) (h.inside (h.minimizer n hz).1 hz)
  rw [par_sub,sub_zero,sub_self,time_norm,Real.norm_eq_abs] at hh
  have he := h.perturbation n h₀ (hz.trans_le h.sub)
  rw [← h.flat n h₀,h.base,sub_zero] at he
  unfold foldBound level
  rw [add_mul,add_mul, mul_assoc h.C (h.C/h.c)]
  have hi := norm_le_norm_sub_add (d.B n (par (h.af n z) z)) (d.B n (par 0 z))
  simp only [Real.norm_eq_abs] at hi
  exact add_le_add (h.af_sq n hz) (hi.trans (add_le_add
    (hh.trans (mul_le_mul_of_nonneg_left (h.af_sq n hz) h.pos.le)) he))

@[simp] theorem af_zero (n : ℕ) : h.af n 0 = 0 := by
  have h₀ : ‖(0:W)‖ < h.rad := by simpa using h.rpos
  exact abs_nonpos_iff.mp (by simpa using h.af_sq n h₀)

@[simp] theorem level_zero (n : ℕ) : h.level n 0 = 0 := by
  rw [level,af_zero,h.base]

theorem level_lipschitz (n : ℕ) (hz : ‖z‖ < h.rad) (hz' : ‖z'‖ < h.rad) :
    |h.level n z - h.level n z'| ≤ h.C*(h.C/h.c + 1)*‖z-z'‖ := by
  have hh := (h.jets n).diff (meanDomain_convex _ _)
    (h.inside (h.minimizer n hz').1 hz') (h.inside (h.minimizer n hz).1 hz)
  rw [Real.norm_eq_abs,par_sub] at hh
  rw [mul_assoc,add_mul,one_mul]
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((norm_par_le _ _).trans (add_le_add_left (h.af_lipschitz n hz hz') _)) h.pos.le)

end FoldPlan

end FoldManifolds
