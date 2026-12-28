module
public import Solution.Dynamics.Time
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated frequency moments and the error at the Galerkin cutoff
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t H K a : ℝ} {Y F : Path} {y z : E}

def mass (m : ℕ) (y : E) : ℝ := ∑ j ∈ Finset.range m, rowEnergy j y

def rowMoment (p : Data) (e : ℝ) (j : ℕ) (y : E) : ℝ :=
  μ p j * (y.fst j)^2 + (e * μ p j) * (y.snd j)^2

def moment (p : Data) (e : ℝ) (m : ℕ) (y : E) : ℝ :=
  ∑ j ∈ Finset.range m, rowMoment p e j y

theorem mass_le (m : ℕ) (y : E) : mass m y ≤ ‖y‖^2 := partial_energy_le _ _

theorem mass_nonneg (m : ℕ) (y : E) : 0 ≤ mass m y :=
  Finset.sum_nonneg fun _ _ => rowEnergy_nonneg _ _

theorem mass_tendsto (y : E) : Tendsto (fun m => mass m y) atTop (𝓝 (‖y‖^2)) :=
  (hasSum_energy y).tendsto_sum_nat

theorem moment_mono (p : Data) (he : 0 ≤ e) (y : E) : Monotone (fun m => moment p e m y) := by
  intro m n h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ =>
    add_nonneg (mul_nonneg (μ_nonneg p j) (sq_nonneg _))
      (mul_nonneg (mul_nonneg he (μ_nonneg p j)) (sq_nonneg _))

theorem mass_continuous (m : ℕ) : Continuous (mass m) :=
  continuous_finsetSum _ fun j _ => rowEnergy_continuous j

theorem moment_continuous (p : Data) (e : ℝ) (m : ℕ) : Continuous (moment p e m) :=
  continuous_finsetSum _ fun j _ =>
    (((fastRow j).continuous.fun_pow 2).const_mul _).add
      (((slowRow j).continuous.fun_pow 2).const_mul _)

/-- The tail term in the weighted energy inequalities tends to zero on the whole
time interval, also for the untruncated equation. -/
theorem integral_mass_error (hY : ContinuousOn Y (Icc l u)) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc l u)) (ht : t ∈ Icc l u) :
    Tendsto (fun m => ∫ r in l..t, w r * (‖Y r‖^2 - mass m (Y r))) atTop (𝓝 0) := by
  have hs : uIoc l t ⊆ Icc l u := by
    rw [uIoc_of_le ht.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have h₁ : uIcc l t ⊆ Icc l u := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hz : (∫ _ in l..t, (0 : ℝ)) = 0 := by simp
  rw [← hz]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun r => |w r| * ‖Y r‖^2)
  · refine Eventually.of_forall fun m => ?_
    exact ((hw.mul ((hY.norm.fun_pow 2).sub ((mass_continuous m).comp_continuousOn hY))).mono
      hs).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun m => Eventually.of_forall fun r _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (mass_le m _))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mass_nonneg _ _)) (abs_nonneg _)
  · exact ((hw.abs.mul (hY.norm.fun_pow 2)).mono h₁).intervalIntegrable
  · refine Eventually.of_forall fun r _ => ?_
    have ht' := (((mass_tendsto (Y r)).const_sub (‖Y r‖^2)).const_mul (w r))
    rw [show w r * (‖Y r‖^2 - ‖Y r‖^2) = 0 by ring] at ht'
    exact ht'

def sqSpeed (k x f : ℝ) := 2*x*(-k*x+f)

def energySpeed (j : ℕ) (p : Data) (e : ℝ) (y z : E) :=
  sqSpeed (μ p j) (y.fst j) (z.fst j) + sqSpeed (e*μ p j) (y.snd j) (z.snd j)

def momentSpeed (j : ℕ) (p : Data) (e : ℝ) (y z : E) :=
  μ p j * sqSpeed (μ p j) (y.fst j) (z.fst j) +
    e*μ p j * sqSpeed (e*μ p j) (y.snd j) (z.snd j)

theorem Evolution.mass_deriv (h : Evolution p n e l u Y F) (ht : t ∈ Ioo l u) (m : ℕ) :
    HasDerivAt (fun r => mass m (Y r))
      (∑ j ∈ Finset.range m, energySpeed j p e (Y t) (F t)) t := by
  apply HasDerivAt.fun_sum (A := fun j r => rowEnergy j (Y r))
  intro j _
  obtain ⟨hf,hs⟩ := h.ode ht j
  simpa [rowEnergy,energySpeed,sqSpeed] using (hf.fun_pow 2).fun_add (hs.fun_pow 2)

theorem Evolution.moment_deriv (h : Evolution p n e l u Y F) (ht : t ∈ Ioo l u) (m : ℕ) :
    HasDerivAt (fun r => moment p e m (Y r))
      (∑ j ∈ Finset.range m, momentSpeed j p e (Y t) (F t)) t := by
  apply HasDerivAt.fun_sum (A := fun j r => rowMoment p e j (Y r))
  intro j _
  obtain ⟨hf,hs⟩ := h.ode ht j
  simpa [rowMoment,momentSpeed,sqSpeed] using ((hf.fun_pow 2).const_mul (μ p j)).fun_add
    ((hs.fun_pow 2).const_mul (e*μ p j))

end FoldManifolds
