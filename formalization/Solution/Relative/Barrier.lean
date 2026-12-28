module
public import Solution.Recovery.Gap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A frequency barrier for finite partial energies
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t s H L h : ℝ} {Y F : Path} {y z : E}

/-- A single cut separating every rate from a fixed strip. -/
def RateBarrier (p : Data) (e H L : ℝ) : Prop :=
  ∀ j, L ≤ |μ p j-H| ∧ L ≤ |e*μ p j-H|

theorem sqSpeed_barrier (k x f H L : ℝ) (hl : 0 ≤ L) (hb : L ≤ |k-H|) :
    k * sqSpeed k x f - H * sqSpeed k x f + 2*H*(k*x^2-H*x^2) ≤ f^2 - L^2*x^2 := by
  have hh := pow_le_pow_left₀ hl hb 2
  rw [sq_abs] at hh
  unfold sqSpeed
  linear_combination sq_nonneg ((k-H)*x-f) + x^2 * hh

theorem RateBarrier.speed (b : RateBarrier p e H L) (hl : 0 ≤ L) (m : ℕ) (y z : E) :
    (∑ j ∈ Finset.range m, momentSpeed j p e y z) -
    H * (∑ j ∈ Finset.range m, energySpeed j p e y z) +
      2*H * (moment p e m y - H * mass m y) ≤ ‖z‖^2 - L^2*mass m y := by
  apply le_trans _ (sub_le_sub_right (mass_le m z) _)
  unfold mass moment
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold momentSpeed energySpeed rowMoment rowEnergy
  linear_combination sqSpeed_barrier (μ p j) (y.fst j) (z.fst j) H L hl (b j).1 +
    sqSpeed_barrier (e*μ p j) (y.snd j) (z.snd j) H L hl (b j).2

namespace Evolution
variable (hY : Evolution p n e l u Y F) (b : RateBarrier p e H L) (hl : 0 ≤ L)
  (hf : ∀ r ∈ Icc l u, ‖F r‖^2 ≤ L^2*‖Y r‖^2)
include hY b hl hf

theorem barrier_error (m : ℕ) (ht : t ∈ Icc l u) :
    freqError p e H 0 l Y m t ≤ freqError p e H 0 l Y m l +
      ∫ r in l..t, (freqWeight H 0 l r*L^2) * (‖Y r‖^2 - mass m (Y r)) := by
  have hw : Continuous (freqWeight H 0 l) :=
    continuous_iff_continuousAt.mpr fun s => (freqWeight_deriv _ _ _ s).continuousAt
  have hm := (mass_continuous m).comp_continuousOn hY.2.1
  have hc : Continuous (fun r => H+0*(r-l)) :=
    continuous_const.add (continuous_const.mul (continuous_id'.sub continuous_const))
  have h₁ := hw.continuousOn.mul (((moment_continuous p e m).comp_continuousOn
    hY.2.1).sub (hc.continuousOn.mul hm))
  refine le_integral_of_deriv (x := freqError p e H 0 l Y m) h₁
    ((hw.mul continuous_const).continuousOn.mul ((hY.2.1.norm.fun_pow 2).sub hm)) ?_ ht
  intro r hr
  have hd := (((hasDerivAt_id' r).sub_const l).const_mul (0:ℝ)).const_add H
  refine ⟨_,?_,(freqWeight_deriv _ _ _ r).mul ((hY.moment_deriv hr m).sub
    (hd.mul (hY.mass_deriv hr m)))⟩
  have hw' : 0 ≤ freqWeight H 0 l r := (Real.exp_pos _).le
  linear_combination freqWeight H 0 l r * b.speed hl m (Y r) (F r) +
    freqWeight H 0 l r * hf r (Ioo_subset_Icc_self hr)

variable (he : 0 ≤ e) (hi : ∀ᶠ m in atTop, moment p e m (Y l) ≤ H * mass m (Y l))
include he hi

theorem barrier_moment (ht : t ∈ Icc l u) (N : ℕ) :
    moment p e N (Y t) ≤ H*‖Y t‖^2 := by
  have hw : Continuous (freqWeight H 0 l) :=
    continuous_iff_continuousAt.mpr fun s => (freqWeight_deriv _ _ _ s).continuousAt
  have hi' := integral_mass_error hY.2.1 (w := fun r => freqWeight H 0 l r*L^2)
    (hw.mul continuous_const).continuousOn ht
  have hm := (((mass_tendsto (Y t)).const_mul H).const_sub
    (moment p e N (Y t))).const_mul (freqWeight H 0 l t)
  have hz : 0 < freqWeight H 0 l t := Real.exp_pos _
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hz
  refine le_of_tendsto_of_tendsto hm hi' ?_
  filter_upwards [hi,eventually_ge_atTop N] with m h₀ hN
  have h1 : freqError p e H 0 l Y m l ≤ 0 := by
    unfold freqError
    simp only [zero_mul, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h₀)
  have hb := (hY.barrier_error b hl hf m ht).trans (add_le_of_nonpos_left h1)
  simp only [freqError,zero_mul,add_zero] at hb
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (moment_mono p he (Y t) hN) _) hz.le).trans hb

theorem barrier_backward (hs : s ∈ Icc l t) (ht : t ≤ u) :
    ‖Y s‖ ≤ Real.exp ((H+1+L^2)*(t-s))*‖Y t‖ := by
  have hr := hY.restrict hs.1 hs.2 ht
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  rw [mul_pow,← Real.exp_nat_mul,← mul_assoc]
  apply hr.backward_mass _ (right_mem_Icc.mpr hs.2)
  intro r h m
  have h' := Icc_subset_Icc hs.1 ht (Ioo_subset_Icc_self h)
  push_cast
  linear_combination 2*hY.barrier_moment b hl hf he hi h' m + hf r h' +
    (1+L^2)*sq_nonneg ‖Y r‖

end Evolution

end FoldManifolds
