module
public import Solution.Spectral.Weights
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The centered cosine integrals and their product frequencies
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable (p : Data)

/-- Unnormalized cosine, with the same origin as the Neumann basis. -/
def wave (j : ℕ) (s : ℝ) := Real.cos ((j:ℝ) * Real.pi * (s + p.L/2) / p.L)

def amplitude (j : ℕ) : ℝ := if j = 0 then 1 else Real.sqrt 2

@[simp] theorem wave_zero (s : ℝ) : wave p 0 s = 1 := by simp [wave]
@[simp] theorem basis_zero (s : ℝ) : basis p 0 s = 1 := by simp [basis]

theorem basis_eq (j : ℕ) (s : ℝ) : basis p j s = amplitude j * wave p j s := by
  by_cases h : j = 0 <;> simp [h, amplitude, basis, wave]

theorem amplitude_bounds (j : ℕ) : amplitude j ∈ Icc 1 2 := by
  by_cases h : j = 0
  · simp [amplitude, h]
  · simp [h, amplitude]

theorem abs_basis_le (j : ℕ) (s : ℝ) : |basis p j s| ≤ 2 := by
  have hl := (amplitude_bounds j).1
  rw [basis_eq, abs_mul, abs_of_pos (zero_lt_one.trans_le hl)]
  exact (mul_le_of_le_one_right (zero_le_one.trans hl)
    (Real.abs_cos_le_one _)).trans (amplitude_bounds j).2

@[fun_prop] theorem continuous_wave (j : ℕ) : Continuous (wave p j) := by
  unfold wave
  fun_prop

@[fun_prop] theorem continuous_basis (j : ℕ) : Continuous (basis p j) := by
  simp_rw [show basis p j = fun s => amplitude j * wave p j s from funext (basis_eq p j)]
  exact continuous_const.mul (continuous_wave _ _)

theorem integral_wave (hL : 0 < p.L) (j : ℕ) :
    (∫ s in (-p.L/2)..(p.L/2), wave p j s) = if j = 0 then p.L else 0 := by
  by_cases h : j = 0
  · subst j
    simp only [wave_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      ite_true]
    ring
  rw [ite_eq_right h]
  let c := (j:ℝ) * Real.pi / p.L
  have hc : c ≠ 0 := by unfold c; positivity
  have e : wave p j = fun s => Real.cos (c * s + c * (p.L/2)) := by
    funext s
    unfold c wave
    ring_nf
  rw [e, intervalIntegral.integral_comp_mul_add Real.cos hc,
    show c * (-p.L/2) + c * (p.L/2) = 0 by ring,
    show c * (p.L/2) + c * (p.L/2) = (j:ℝ)*Real.pi by
      unfold c; field_simp; ring,
    integral_cos, Real.sin_nat_mul_pi, Real.sin_zero, sub_self, smul_zero]

theorem integral_basis (hL : 0 < p.L) (j : ℕ) :
    (∫ s in (-p.L/2)..(p.L/2), basis p j s) = if j = 0 then p.L else 0 := by
  simp_rw [basis_eq]
  rw [intervalIntegral.integral_const_mul, integral_wave p hL]
  by_cases h : j = 0 <;> simp [h, amplitude]

/-- The absolute difference of two natural frequencies. -/
def beat (j k : ℕ) := j - k + (k - j)

theorem beat_comm (j k : ℕ) : beat j k = beat k j := Nat.add_comm _ _
@[simp] theorem beat_eq_zero (j k : ℕ) : beat j k = 0 ↔ j = k := by unfold beat; omega

theorem wave_mul_wave (j k : ℕ) (s : ℝ) :
    2 * (wave p j s * wave p k s) = wave p (j+k) s + wave p (beat j k) s := by
  have hdiff : wave p (beat j k) s =
      Real.cos ((j:ℝ)*Real.pi*(s + p.L/2)/p.L - (k:ℝ)*Real.pi*(s + p.L/2)/p.L) := by
    rcases le_total k j with hj|hk
    · rw [beat, Nat.sub_eq_zero_of_le hj, add_zero, wave, Nat.cast_sub hj]
      ring_nf
    · rw [beat, Nat.sub_eq_zero_of_le hk, zero_add, wave, Nat.cast_sub hk,
        ← Real.cos_neg ((j:ℝ)*Real.pi*(s + p.L/2)/p.L - _)]
      ring_nf
  rw [hdiff, wave, wave, wave, Nat.cast_add, add_mul, add_mul, add_div,
    Real.cos_add, Real.cos_sub]
  ring

theorem integral_wave_mul (hL : 0 < p.L) (j k : ℕ) :
    2 * (∫ s in (-p.L/2)..(p.L/2), wave p j s * wave p k s) =
    (if j+k = 0 then p.L else 0) + if j = k then p.L else 0 := by
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [wave_mul_wave]
  rw [intervalIntegral.integral_add ((continuous_wave p _).intervalIntegrable _ _)
      ((continuous_wave p _).intervalIntegrable _ _), integral_wave p hL, integral_wave p hL]
  simp only [beat_eq_zero]

theorem integral_basis_mul (hL : 0 < p.L) (j k : ℕ) :
    (∫ s in (-p.L/2)..(p.L/2), basis p j s * basis p k s) =
      if j = k then p.L else 0 := by
  have e : ∀ s, basis p j s * basis p k s =
      (amplitude j * amplitude k) * (wave p j s * wave p k s) := by
    intro s
    rw [basis_eq, basis_eq]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  have h := integral_wave_mul p hL j k
  by_cases hjk : j = k
  · subst k
    by_cases hj : j = 0
    · subst j
      simp [amplitude, intervalIntegral.integral_const]
      ring
    · simp [hj, amplitude, ← sq, Real.sq_sqrt] at h ⊢
      exact h
  · have hne : j+k ≠ 0 := by omega
    simp only [hne, hjk, ite_false, add_zero] at h ⊢
    rw [show (∫ s in (-p.L/2)..(p.L/2), wave p j s * wave p k s) = 0 by linarith,
      mul_zero]

theorem integral_wave_basis_zero (hL : 0 < p.L) {j k : ℕ} (h : j ≠ k) :
    (∫ s in (-p.L/2)..(p.L/2), wave p j s * basis p k s) = 0 := by
  have f := integral_basis_mul p hL j k
  simp_rw [basis_eq p j, mul_assoc] at f
  rw [intervalIntegral.integral_const_mul, ite_eq_right h] at f
  exact (mul_eq_zero.mp f).resolve_left (zero_lt_one.trans_le (amplitude_bounds j).1).ne'

theorem integral_triple_zero (hL : 0 < p.L) {j k l : ℕ}
    (hs : j+k ≠ l) (hd : beat j k ≠ l) :
    (∫ s in (-p.L/2)..(p.L/2), basis p j s * basis p k s * basis p l s) = 0 := by
  have e : ∀ s, basis p j s * basis p k s * basis p l s =
      (amplitude j * amplitude k / 2) *
      (wave p (j+k) s * basis p l s + wave p (beat j k) s * basis p l s) := by
    intro s
    rw [← add_mul, ← wave_mul_wave, basis_eq p j, basis_eq p k]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun s => wave p (j+k) s * basis p l s)
      (g := fun s => wave p (beat j k) s * basis p l s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_wave_basis_zero p hL hs, integral_wave_basis_zero p hL hd, add_zero, mul_zero]

end FoldManifolds
