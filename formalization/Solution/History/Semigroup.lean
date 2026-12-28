module
public import Solution.Dynamics.Semigroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strictly decaying part of the frozen fast semigroup
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


/-- The max norm keeps the mean and the mean-zero estimates separate. -/
abbrev Phase := ℝ × X
abbrev History := ℝ → Phase

def historyWeight (α t : ℝ) := Real.exp (-α * min t 0)

variable {p : Data} {t r α β : ℝ}

theorem historyWeight_pos (α t : ℝ) : 0 < historyWeight α t := Real.exp_pos _

theorem historyWeight_one (hα : 0 ≤ α) (t : ℝ) : 1 ≤ historyWeight α t :=
  Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα) (min_le_right _ _))

theorem historyWeight_continuous (α : ℝ) : Continuous (historyWeight α) := by
  unfold historyWeight; fun_prop

theorem historyWeight_add (α β t : ℝ) :
    historyWeight (α+β) t = historyWeight α t * historyWeight β t := by
  simp only [historyWeight,neg_add,add_mul,Real.exp_add]

theorem historyWeight_mono (h : α ≤ β) (t : ℝ) : historyWeight α t ≤ historyWeight β t :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg h) (min_le_right _ _))

theorem historyWeight_anti (hα : 0 ≤ α) (h : r ≤ t) : historyWeight α t ≤ historyWeight α r :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_min_right _ h) (neg_nonpos.mpr hα))

@[simp] theorem historyWeight_zero (α : ℝ) : historyWeight α 0 = 1 := by simp [historyWeight]

theorem historyWeight_back (α t : ℝ) (hr : 0 ≤ r) :
    historyWeight α (min t 0 - r) = historyWeight α t * Real.exp (α*r) := by
  simp only [historyWeight,min_eq_left (sub_nonpos.mpr ((min_le_right t 0).trans hr)),← Real.exp_add]
  congr 1; ring

def heatQ (p : Data) (t : ℝ) (x : X) := diagonal (damping (μ p) t) (Q x)

theorem heatQ_continuous (p : Data) : Continuous (fun v : ℝ × X => heatQ p v.1 v.2) :=
  (continuous_diagonal (damping_le (μ p)) (fun j => by unfold damping; fun_prop)).comp
    (f := fun z : ℝ × X => (z.1,removeCL z.2))
    (continuous_fst.prodMk (removeCL.continuous.comp continuous_snd))

theorem heatQ_coord (p : Data) (ht : 0 ≤ t) (x : X) (j : ℕ) :
    heatQ p t x j = Real.exp (-μ p j * t) * Q x j := by
  rw [heatQ,diagonal_apply (damping_le _ _),damping,max_eq_right ht,max_eq_right (μ_nonneg _ _)]

theorem heatQ_norm (p : Data) (ht : 0 ≤ t) (x : X) :
    ‖heatQ p t x‖ ≤ Real.exp (-μ p 1 * t) * ‖x‖ := by
  apply norm_le_of_coords_mul (Real.exp_pos _).le
  intro j
  rw [heatQ_coord p ht,abs_mul,abs_of_pos (Real.exp_pos _),Q_apply]
  cases j with
  | zero => simp; positivity
  | succ j =>
    simp only [Nat.succ_ne_zero,↓reduceIte]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (μ_mono p (Nat.succ_pos j))) ht)) (abs_nonneg _)

theorem heatQ_sub (p : Data) (t : ℝ) (x y : X) : heatQ p t (x-y) = heatQ p t x - heatQ p t y := by
  rw [heatQ,Q_sub,diagonal_sub (damping_le _ _)]
  rfl

theorem heatQ_smul (p : Data) (t c : ℝ) (x : X) : heatQ p t (c • x) = c • heatQ p t x :=
  ((diagonalCL (damping_le (μ p) t)).comp removeCL).map_smul c x


end FoldManifolds
