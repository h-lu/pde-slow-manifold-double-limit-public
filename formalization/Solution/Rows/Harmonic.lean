module
public import Solution.Prefix.Column
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A telescoping estimate for interactions of different squared frequencies
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e M L D : ℝ} {m j k n : ℕ}

def crossWeight (j k : ℕ) : ℝ := 1 / (j*k*((k:ℝ)-j))

def logTail (j : ℕ) := 4*((harmonic j:ℝ)+2) / j

theorem harmonic_nonneg_real (m : ℕ) : 0 ≤ (harmonic m : ℝ) := by
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  positivity

theorem harmonic_step (m : ℕ) :
    (harmonic (m+1) : ℝ) = (harmonic m : ℝ) + ((m:ℝ)+1)⁻¹ := by
  simp

theorem harmonic_mono_real : Monotone (fun j => (harmonic j:ℝ)) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [harmonic_step]
  exact le_add_of_nonneg_right (by positivity)

theorem crossWeight_sum (hj : 0 < j) (hn : j < n) :
    ∑ k ∈ Finset.Ico (j+1) n, crossWeight j k ≤ (harmonic j:ℝ)/(j:ℝ)^2 := by
  have hi (a : ℕ) (ha : j ≤ a) :
      ∑ k ∈ Finset.Ico (j+1) (a+1), crossWeight j k =
        ((harmonic (a-j):ℝ) - harmonic a + harmonic j)/(j:ℝ)^2 := by
    induction a,ha using Nat.le_induction with
    | base => simp
    | succ a ha ih =>
      rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ ha),ih,Nat.succ_sub ha,harmonic_step,
        harmonic_step,Nat.cast_sub ha,crossWeight,Nat.cast_add_one]
      have h : 0 < (a:ℝ)+1-j := by exact sub_pos.mpr (by exact_mod_cast Nat.lt_succ_of_le ha)
      have h' : 0 < (a:ℝ)-j+1 := by linarith
      field_simp
      ring
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [hi a (by omega)]
  exact div_le_div_of_nonneg_right (add_le_of_nonpos_left
    (sub_nonpos.mpr (harmonic_mono_real (Nat.sub_le a j)))) (sq_nonneg _)

theorem logTail_difference (hj : 0 < j) :
    (1+2*(harmonic j:ℝ))/(j:ℝ)^2 + logTail (j+1) ≤ logTail j := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hh := harmonic_nonneg_real j
  rw [logTail,logTail,harmonic_step,Nat.cast_add_one]
  field_simp
  nlinarith only [mul_nonneg hh (sub_nonneg.mpr (show 1 ≤ (j:ℝ)^2 by nlinarith)),
    hj',sq_nonneg (j:ℝ)]

theorem log2_lower (hm : 0 < m) : 1/2 ≤ Real.log (2*(m:ℝ)) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  have hc : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact le_trans (show 1/2 ≤ Real.log 2 by linarith)
    (Real.log_le_log (by norm_num) (by linarith))

theorem logTail_bound (hm : 0 < m) :
    logTail m ≤ (8 * Real.log (2*m))^2 / (m:ℝ) := by
  have hh : Real.log m ≤ Real.log (2*m) := Real.log_le_log (by positivity) (by linarith)
  have ht := log2_lower hm
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [harmonic_le_one_add_log m]


end FoldManifolds

