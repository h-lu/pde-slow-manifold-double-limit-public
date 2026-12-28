module
public import Solution.Composition.Beats
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact finite-section norms for arbitrary observation orders
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable (p : Data)

def weighted (p : Data) (s : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) : X :=
  pack fun j => if j ∈ S then (q p j)^(s/2)*c j else 0

def energySum (p : Data) (s : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :=
  ∑ j ∈ S, (q p j)^s * (c j)^2

theorem weighted_apply (s : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (j : ℕ) :
    weighted p s S c j = if j ∈ S then (q p j)^(s/2)*c j else 0 :=
  pack_apply (pack_finite (s := S) fun _ hi => ite_eq_right hi) _

theorem weighted_of_mem (s : ℝ) {S : Finset ℕ} (c : ℕ → ℝ) {j : ℕ} (hj : j ∈ S) :
    weighted p s S c j = (q p j)^(s/2)*c j := by rw [weighted_apply,ite_eq_left hj]

theorem weighted_abs (s : ℝ) {S : Finset ℕ} (c : ℕ → ℝ) {j : ℕ} (hj : j ∈ S) :
    |weighted p s S c j| = (q p j)^(s/2)*|c j| := by
  rw [weighted_of_mem p _ _ hj,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (q_pos p _) _)]

theorem weighted_sq (s : ℝ) {S : Finset ℕ} (c : ℕ → ℝ) {j : ℕ} (hj : j ∈ S) :
    (weighted p s S c j)^2 = (q p j)^s*(c j)^2 := by
  rw [weighted_of_mem p s c hj,mul_pow,← Real.rpow_mul_natCast (q_pos p j).le]
  norm_num

theorem weighted_norm (s : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    ‖weighted p s S c‖^2 = energySum p s S c := by
  refine ((hasSum_sq _).unique (hasSum_sum_of_ne_finset_zero (s := S)
    (fun j hj => by simp [weighted_apply,hj]))).trans ?_
  exact Finset.sum_congr rfl fun _ hj => weighted_sq p _ _ hj

theorem weighted_inner (s : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (z : X) :
    inner ℝ (weighted p s S c) z = ∑ j ∈ S, (q p j)^(s/2)*c j*z j := by
  refine ((coord_inner _ _).unique (hasSum_sum_of_ne_finset_zero (s := S)
    (fun j hj => by simp [weighted_apply,hj]))).trans ?_
  exact Finset.sum_congr rfl fun j hj => by rw [weighted_of_mem p _ _ hj]

theorem energySum_nonneg (s : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    0 ≤ energySum p s S c := by rw [← weighted_norm]; positivity

theorem energySum_mono {s t : ℝ} (hst : s ≤ t) (S : Finset ℕ) (c : ℕ → ℝ) :
    energySum p s S c ≤ energySum p t S c :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_q p j) hst) (sq_nonneg _)

theorem sumEnergy_eq (s : ℝ) (S : Finset ℕ) (u v : ℕ → ℝ) :
    sumEnergy p s S u v = energySum p s S u + energySum p s S v := by
  simp only [sumEnergy,energySum,inputSq,mul_add,Finset.sum_add_distrib]

theorem sumEnergy_mono {s t : ℝ} (hst : s ≤ t) (S : Finset ℕ) (u v : ℕ → ℝ) :
    sumEnergy p s S u v ≤ sumEnergy p t S u v := by
  rw [sumEnergy_eq,sumEnergy_eq]
  exact add_le_add (energySum_mono _ hst _ _) (energySum_mono _ hst _ _)

theorem finite_dual {s : ℝ} {S : Finset ℕ} {c : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ z : X, (∑ j ∈ S, (q p j)^(s/2)*c j*z j) ≤ D * ‖z‖) :
    energySum p s S c ≤ D^2 := by
  let a := weighted p s S c
  have he := h a
  rw [← weighted_inner] at he
  change inner ℝ a a ≤ _ at he
  rw [real_inner_self_eq_norm_sq] at he
  rw [← weighted_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [norm_nonneg a] : ‖a‖ ≤ D) _


end FoldManifolds
