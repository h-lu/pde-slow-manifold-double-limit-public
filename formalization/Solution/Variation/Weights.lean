module
public import Solution.Variation.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative weights of consecutive mixed increments
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t i K b C M H D A B U V a : ℝ} {n l j k : ℕ}
  {x y w : E} {z : ℝ × E}

/-- Weight used after adding row j, with no growth in the future. -/
def pastWeight (p : Data) (e τ : ℝ) (j : ℕ) (t : ℝ) := min 1 (tilt p e τ j t)

def pulse (d τ t : ℝ) := Real.exp (-d*|t-τ|)

theorem pulse_pos (d τ t : ℝ) : 0 < pulse d τ t := Real.exp_pos _

theorem pulse_le (hd : 0 ≤ D) (τ t : ℝ) : pulse D τ t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (abs_nonneg _))

theorem pulse_area {s u : ℝ} (hd : 0 < D) (τ : ℝ) :
    Area s u (2*D⁻¹) (pulse D τ) := by
  refine ⟨by unfold pulse; fun_prop,fun r _ => (pulse_pos _ _ _).le,?_⟩
  have h₀ : Continuous (pulse D τ) := by unfold pulse; fun_prop
  have hi (r) : ‖∫ t in r..τ, pulse D τ t‖ ≤ 1/D := by
    apply norm_integral_decaying hd zero_le_one
    intro t _
    rw [Real.norm_eq_abs,abs_of_pos (pulse_pos _ _ _),pulse,abs_sub_comm,mul_one]
  have h₁ := hi u
  rw [intervalIntegral.integral_symm,norm_neg] at h₁
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₀.intervalIntegrable s τ)
    (h₀.intervalIntegrable τ u)]
  linarith only [(le_abs_self _).trans (hi s),(le_abs_self _).trans h₁,one_div D]

theorem pastWeight_pos (p : Data) (e τ : ℝ) (j : ℕ) (t : ℝ) : 0 < pastWeight p e τ j t :=
  lt_min zero_lt_one (tilt_pos _ _ _ _ _)

theorem pastWeight_le (p : Data) (e τ : ℝ) (j : ℕ) (t : ℝ) : pastWeight p e τ j t ≤ 1 :=
  min_le_left _ _

theorem slowRate_nonneg (p : Data) (he : 0 ≤ e) (j : ℕ) : 0 ≤ slowRate p e j :=
  mul_nonneg he (μ_nonneg p _)

theorem slowRate_mono (p : Data) (he : 0 ≤ e) : Monotone (slowRate p e) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (μ_mono p h) he

theorem pastWeight_future (p : Data) (he : 0 ≤ e) (j : ℕ) (ht : τ ≤ t) :
    pastWeight p e τ j t = 1 :=
  min_eq_left (Real.one_le_exp_iff.mpr (mul_nonneg (slowRate_nonneg _ he _) (sub_nonneg.mpr ht)))

theorem pastWeight_past (p : Data) (he : 0 ≤ e) (j : ℕ) (ht : t ≤ τ) :
    pastWeight p e τ j t = tilt p e τ j t :=
  min_eq_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (slowRate_nonneg _ he _)
    (sub_nonpos.mpr ht)))

theorem pastWeight_antitone (p : Data) (he : 0 ≤ e) (τ t : ℝ) :
    Antitone (fun j => pastWeight p e τ j t) := by
  intro j k hj
  rcases le_total τ t with ht|ht
  · simp only [pastWeight_future p he _ ht,le_refl]
  · exact min_le_min le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
      (slowRate_mono p he hj) (sub_nonpos.mpr ht)))

theorem pastWeight_factor (p : Data) (he : 0 ≤ e) (τ t : ℝ) (hj : j ≤ k) :
    pastWeight p e τ k t / tilt p e τ j t ≤ 1 :=
  (div_le_one (tilt_pos _ _ _ _ _)).mpr ((pastWeight_antitone p he τ t hj).trans (min_le_right _ _))

theorem pastWeight_step (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j) (ht : t ≤ τ) :
    tilt p e τ j t ≤ pulse (bandWidth p e j) τ t * pastWeight p e τ (j-1) t := by
  have h₁ := slowGap_separated (j := j) (k := j-1) hL he (by omega)
  rw [slowGap,abs_of_nonpos (sub_nonpos.mpr (slowRate_mono p he.le (Nat.sub_le _ _)))] at h₁
  rw [pastWeight_past p he.le _ ht,pulse,tilt,tilt,← Real.exp_add,Real.exp_le_exp,
    abs_of_nonpos (sub_nonpos.mpr ht)]
  linarith only [mul_le_mul_of_nonpos_right h₁ (sub_nonpos.mpr ht)]

theorem bandWidth_le_rate (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j) :
    bandWidth p e j ≤ slowRate p e j := by
  have h := slowGap_separated (j := j) (k := 0) hL he hj.ne
  rw [slowGap,show slowRate p e 0 = 0 by simp [slowRate,μ],zero_sub,abs_neg,
    abs_of_nonneg (slowRate_nonneg p he.le j)] at h
  exact h

theorem StepGate.pulse {L R : ℝ} (g : StepGate p e j L R H D)
    (τ : ℝ) :
    Area (past p e) (last p e) (2*D*rowDecay p j) (FoldManifolds.pulse (bandWidth p e j) τ) := by
  apply (pulse_area g.gap τ).mono
  have hd := g.pos
  rw [bandWidth,mul_inv,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left g.inv (by norm_num)) (inv_le_rowDecay _ g.row)
    (by positivity) (by positivity)

end FoldManifolds
