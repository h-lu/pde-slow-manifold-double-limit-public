module
public import Solution.Window.Cutoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The integer starting dimension and its exponential separation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

theorem inv_exp_limit {C : ℝ} (hc : 0 < C) :
    Tendsto (fun e : ℝ => C/e) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)

theorem inverse_power_exp (n : ℕ) :
    Tendsto (fun e : ℝ => e⁻¹^n * Real.exp (-e⁻¹)) (𝓝[>] 0) (𝓝 0) :=
  (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_inv_nhdsGT_zero

theorem log_factor_small (B : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Real.exp (-e⁻¹) * (3 + B/e) ≤ e^10 := by
  have h := ((inverse_power_exp 10).const_mul 3).add ((inverse_power_exp 11).const_mul B)
  have hm : ∀ᶠ e in 𝓝[>] (0:ℝ),
      3*(e⁻¹^10*Real.exp (-e⁻¹)) + B*(e⁻¹^11*Real.exp (-e⁻¹)) < 1 :=
    h.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hm] with e he h'
  have hp : 0 < e := he
  apply le_of_lt
  refine (mul_lt_mul_iff_right₀ (show 0 < e⁻¹^10 by positivity)).mp ?_
  convert h' using 1
  · rw [div_eq_mul_inv]
    ring
  · field_simp

variable (p : Data)

theorem deltaH_pos (hh : 1/2 < p.h) : 0 < deltaH p :=
  sub_pos.mpr (lt_min hh (by norm_num))

theorem J_lower (e : ℝ) : Real.exp (p.B/e) ≤ J p e := Nat.le_ceil _

theorem J_upper {e : ℝ} (hb : 0 ≤ p.B) (he : 0 < e) : (J p e : ℝ) ≤ 2*Real.exp (p.B/e) := by
  have h₁ := Nat.ceil_lt_add_one (Real.exp_pos (p.B/e)).le
  have h₂ := Real.one_le_exp_iff.mpr (div_nonneg hb he.le)
  unfold J
  linarith

theorem J_tendsto (hb : 0 < p.B) : Tendsto (J p) (𝓝[>] 0) atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp (inv_exp_limit hb))

theorem log_two_J {e : ℝ} (hb : 0 ≤ p.B) (he : 0 < e) :
    Real.log (2*J p e) ∈ Icc 0 (3+p.B/e) := by
  have hj : 1 ≤ (J p e : ℝ) := by exact_mod_cast J_pos p e
  refine ⟨Real.log_nonneg (by linarith),?_⟩
  calc
    _ ≤ Real.log (4*Real.exp (p.B/e)) := Real.log_le_log (by linarith)
      (by linarith [J_upper p hb he])
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem J_decay {C e : ℝ} (he : 0 < e) (hh : 1/2 < p.h)
    (hb : 10*C + 1 ≤ p.B * deltaH p) :
    Real.exp (C/e)^10 * (J p e:ℝ)^(-deltaH p) ≤ Real.exp (-e⁻¹) := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (J_lower p e)
    (neg_nonpos.mpr (deltaH_pos p hh).le)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.exp (C/e)^10)).trans ?_
  rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  field_simp
  linarith

theorem eventually_separated {C : ℝ} (hh : 1/2 < p.h) (hb : 1 ≤ p.B)
    (hB : (10*C+1)/deltaH p ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Separated p C e := by
  filter_upwards [self_mem_nhdsWithin,log_factor_small p.B] with e he h
  have ht := log_two_J p (zero_le_one.trans hb) he
  exact (mul_le_mul (J_decay p he hh ((div_le_iff₀ (deltaH_pos p hh)).mp hB))
    ht.2 ht.1 (Real.exp_pos _).le).trans h

end FoldManifolds

