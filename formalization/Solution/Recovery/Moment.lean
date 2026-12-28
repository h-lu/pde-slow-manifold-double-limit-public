module
public import Solution.Recovery.Energy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A frequency bound that is uniform in the rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t H K a : ℝ} {Y F : Path} {y z : E}

theorem sqSpeed_moment (k x f H : ℝ) :
    k * sqSpeed k x f - H * sqSpeed k x f + 2*H*(k*x^2-H*x^2) ≤ f^2 := by
  unfold sqSpeed
  linear_combination sq_nonneg ((k-H)*x-f) + sq_nonneg ((k-H)*x)

theorem energySpeed_moment (p : Data) (e H : ℝ) (j : ℕ) (y z : E) :
    momentSpeed j p e y z - H * energySpeed j p e y z +
    2*H * (rowMoment p e j y - H * rowEnergy j y) ≤ rowEnergy j z := by
  unfold momentSpeed energySpeed rowMoment rowEnergy
  linear_combination sqSpeed_moment (μ p j) (y.fst j) (z.fst j) H +
    sqSpeed_moment (e*μ p j) (y.snd j) (z.snd j) H

theorem massSpeed_moment (p : Data) (e H : ℝ) (m : ℕ) (y z : E) :
    (∑ j ∈ Finset.range m, momentSpeed j p e y z) -
    H * (∑ j ∈ Finset.range m, energySpeed j p e y z) +
      2*H * (moment p e m y - H * mass m y) ≤ ‖z‖^2 := by
  apply le_trans _ (mass_le m z)
  unfold mass moment
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => energySpeed_moment _ _ _ _ _ _

/-- Shift the reference frequency at rate K to absorb the square of the forcing. -/
def freqWeight (H K l r : ℝ) : ℝ := Real.exp (2*H*r+K*(r-l)^2)

theorem freqWeight_deriv (H K l t : ℝ) :
    HasDerivAt (freqWeight H K l) (freqWeight H K l t * (2*(H+K*(t-l)))) t := by
  have hr := hasDerivAt_id' t
  convert ((hr.const_mul (2*H)).fun_add (((hr.sub_const l).fun_pow 2).const_mul K)).exp
    using 1
  · rfl
  · norm_num [freqWeight]
    ring

def freqError (p : Data) (e H K l : ℝ) (Y : Path) (m : ℕ) (r : ℝ) : ℝ :=
  freqWeight H K l r * (moment p e m (Y r) - (H + K*(r-l))*mass m (Y r))

theorem Evolution.freq_error (h : Evolution p n e l u Y F)
    (hf : ∀ r ∈ Icc l u, ‖F r‖^2 ≤ K*‖Y r‖^2) (H : ℝ) (m : ℕ) (ht : t ∈ Icc l u) :
    freqError p e H K l Y m t ≤ freqError p e H K l Y m l +
      ∫ r in l..t, (freqWeight H K l r*K) * (‖Y r‖^2 - mass m (Y r)) := by
  have hw : Continuous (freqWeight H K l) :=
    continuous_iff_continuousAt.mpr fun s => (freqWeight_deriv _ _ _ s).continuousAt
  have hm := (mass_continuous m).comp_continuousOn h.2.1
  have hc : Continuous (fun r => H+K*(r-l)) :=
    continuous_const.add (continuous_const.mul (continuous_id'.sub continuous_const))
  have h₁ := hw.continuousOn.mul (((moment_continuous p e m).comp_continuousOn
    h.2.1).sub (hc.continuousOn.mul hm))
  refine le_integral_of_deriv (x := freqError p e H K l Y m) h₁
    ((hw.mul continuous_const).continuousOn.mul ((h.2.1.norm.fun_pow 2).sub hm)) ?_ ht
  intro r hr
  have hd := (((hasDerivAt_id' r).sub_const l).const_mul K).const_add H
  refine ⟨_,?_,(freqWeight_deriv _ _ _ r).mul ((h.moment_deriv hr m).sub
    (hd.mul (h.mass_deriv hr m)))⟩
  have hb := (massSpeed_moment p e (H+K*(r-l)) m (Y r) (F r)).trans
    (hf r (Ioo_subset_Icc_self hr))
  have hw' : 0 ≤ freqWeight H K l r := (Real.exp_pos _).le
  linear_combination freqWeight H K l r * hb

/-- A partial moment at any time is bounded by the total mass times a prescribed
frequency. No division by the mass and no summability of differentiated series
is needed. -/
theorem Evolution.moment_bound (h : Evolution p n e l u Y F) (he : 0 ≤ e)
    (hf : ∀ r ∈ Icc l u, ‖F r‖^2 ≤ K*‖Y r‖^2)
    (hi : ∀ᶠ m in atTop, moment p e m (Y l) ≤ H * mass m (Y l))
    (ht : t ∈ Icc l u) (N : ℕ) :
    moment p e N (Y t) ≤ (H+K*(t-l))*‖Y t‖^2 := by
  have hw : Continuous (freqWeight H K l) :=
    continuous_iff_continuousAt.mpr fun s => (freqWeight_deriv _ _ _ s).continuousAt
  have hi' := integral_mass_error h.2.1 (w := fun r => freqWeight H K l r*K)
    (hw.mul continuous_const).continuousOn ht
  have hm := (((mass_tendsto (Y t)).const_mul (H+K*(t-l))).const_sub
    (moment p e N (Y t))).const_mul (freqWeight H K l t)
  have hz : 0 < freqWeight H K l t := Real.exp_pos _
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hz
  refine le_of_tendsto_of_tendsto hm hi' ?_
  filter_upwards [hi,eventually_ge_atTop N] with m h₀ hN
  have h1 : freqError p e H K l Y m l ≤ 0 := by
    unfold freqError
    simp only [sub_self, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h₀)
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (moment_mono p he (Y t) hN) _) hz.le).trans
    ((h.freq_error hf H m ht).trans (add_le_of_nonpos_left h1))

end FoldManifolds
