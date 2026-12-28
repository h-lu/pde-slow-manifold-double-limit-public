module
public import Solution.Composition.Fractional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two frequencies in an even multiplier acting on an odd derivative
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {g : ℝ → ℝ}

def waveRow (p : Data) (g : ℝ → ℝ) (j : ℕ) :=
  integralX p (fun s => g s * wave p j s) / p.L

theorem waveRow_le (p : Data) (g : ℝ → ℝ) (j : ℕ) :
    |waveRow p g j| ≤ |scalarMode p g j| := by
  have he : scalarMode p g j = amplitude j * waveRow p g j := by
    simp only [scalarMode,basis_eq,mul_left_comm (g _) (amplitude j),integralX_const_mul,
      waveRow,mul_div_assoc]
  rw [he, abs_mul, abs_of_pos (zero_lt_one.trans_le (amplitude_bounds j).1)]
  exact le_mul_of_one_le_left (abs_nonneg _) (amplitude_bounds j).1

def oddInteraction (p : Data) (g : ℝ → ℝ) (k l : ℕ) :=
  analysisRow p (sine p) (fun s => g s * sine p k s) l

theorem oddInteraction_eq (hL : 0 < p.L) (hg : ContinuousOn g (spatial p)) (k l : ℕ) :
    oddInteraction p g k l = (amplitude k * amplitude l / 2) *
      (waveRow p g (beat k l) - waveRow p g (k+l)) := by
  have he (s : ℝ) : g s * sine p k s * sine p l s =
      (amplitude k * amplitude l / 2) *
      (g s * wave p (beat k l) s - g s * wave p (k+l) s) := by
    rw [mul_assoc,sine_product,basis_eq,basis_eq]
    linear_combination (g s * amplitude k * amplitude l / 2) * wave_mul_wave p k l s
  simp only [oddInteraction,analysisRow,he]
  rw [integralX_const_mul, integralX_sub p hL
    (hg.fun_mul (continuous_wave p _).continuousOn) (hg.fun_mul (continuous_wave p _).continuousOn),
    mul_div_assoc, sub_div]
  rfl

theorem oddInteraction_bound (hL : 0 < p.L) (hg : ContinuousOn g (spatial p))
    {k l : ℕ} {T : Finset ℕ} (hs : k+l ∈ T) (hd : beat k l ∈ T) :
    |oddInteraction p g k l| ≤
      4 * ∑ j ∈ T, if Resonant j k l then |scalarMode p g j| else 0 := by
  rw [oddInteraction_eq hL hg,abs_mul]
  have ha := amplitude_bounds k
  have hb := amplitude_bounds l
  have hc : |amplitude k * amplitude l / 2| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [ha.1,ha.2,hb.1,hb.2]
  have hr (j : ℕ) (hj : j ∈ T) (hd : Resonant j k l) :
      |waveRow p g j| ≤ ∑ i ∈ T, if Resonant i k l then |scalarMode p g i| else 0 := by
    refine (waveRow_le p g j).trans ?_
    have hv := Finset.single_le_sum (f := fun i => if Resonant i k l then
      |scalarMode p g i| else 0) (fun i _ => by split <;> simp) hj
    rw [ite_eq_left hd] at hv
    exact hv
  have hd' := hr _ hd (by unfold Resonant beat; omega)
  have hs' := hr _ hs (.inr (.inr rfl))
  apply (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
  linarith [abs_sub (waveRow p g (beat k l)) (waveRow p g (k+l))]

theorem odd_product_formula (hL : 0 < p.L) (hg : ContinuousOn g (spatial p))
    (S : Finset ℕ) (c : ℕ → ℝ) (l : ℕ) :
    analysisRow p (sine p) (fun s => g s * fourierSum (sine p) S c s) l =
      ∑ k ∈ S, c k * oddInteraction p g k l := by
  have he (s : ℝ) : g s * fourierSum (sine p) S c s * sine p l s =
      ∑ k ∈ S, c k * (g s * sine p k s * sine p l s) := by
    simp only [fourierSum,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [analysisRow,he,integralX]
  rw [intervalIntegral.integral_finsetSum
    (f := fun k s => c k * (g s * sine p k s * sine p l s)) (fun k _ =>
      ((((hg.fun_mul (continuous_sine p k).continuousOn).fun_mul
        (continuous_sine p l).continuousOn).const_mul (c k)).intervalIntegrable_of_Icc
          (spatial_le p hL))),Finset.sum_div]
  simp only [intervalIntegral.integral_const_mul,mul_div_assoc,oddInteraction,analysisRow,integralX]


end FoldManifolds

