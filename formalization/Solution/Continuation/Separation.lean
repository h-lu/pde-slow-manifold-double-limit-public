module
public import Solution.Continuation.OneStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict exponent margin forced by the frozen separation condition
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l j n : ℕ} {e K b C M H D R c C₀ C₁ ζ T : ℝ}

theorem positive_power_budget (B a : ℝ) (hc : 0 < c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), B * e^(-a) ≤ Real.exp (c/e) := by
  have h : Tendsto (fun e => e/c) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0:ℝ)))).div_const c
    · filter_upwards [self_mem_nhdsWithin] with e he using div_pos he hc
  filter_upwards [h.eventually (absorb_inverse_power (B*c^(-a)) a (le_refl (1:ℝ))),
    self_mem_nhdsWithin] with e hh he
  have hp : 0 < e := he
  rw [Real.div_rpow hp.le hc.le,one_div,inv_div] at hh
  rwa [mul_assoc,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc (-a)).ne'] at hh

theorem positive_const_budget (B : ℝ) (hc : 0 < c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), B ≤ Real.exp (c/e) :=
  (Real.tendsto_exp_atTop.comp (inv_exp_limit hc)).eventually (eventually_ge_atTop _)

theorem positive_over_budget (B : ℝ) (hc : 0 < c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), B/e ≤ Real.exp (c/e) := by
  simpa only [Real.rpow_neg_one,← div_eq_mul_inv] using positive_power_budget B 1 hc

theorem separation_gap (hh : 1/2 < p.h) (hB : 1 ≤ p.B)
    (hs : ∀ᶠ e in 𝓝[>] (0:ℝ), Separated p C₀ e) :
    10*C₀ < p.B*deltaH p := by
  have hd := deltaH_pos p hh
  have h₀ : 0 < (2:ℝ)^(-deltaH p) / 2 := by positivity
  obtain ⟨e,he,he',he''⟩ :=
    (hs.and ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT h₀)))).exists
  have hp : 0 < e := he'.1
  have h₁ := J_upper p (zero_le_one.trans hB) hp
  have h₂ := Real.rpow_le_rpow_of_nonpos
    (show 0 < (J p e:ℝ) by exact_mod_cast J_pos p e) h₁ (neg_nonpos.mpr hd.le)
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le,← Real.exp_mul] at h₂
  by_contra! hbad
  have h₃ : 1 ≤ Real.exp (C₀/e)^10 * Real.exp (p.B/e * -deltaH p) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
    push_cast
    field_simp
    linarith
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (Real.exp_pos (C₀/e)).le 10))
    (log2_lower (J_pos p e)) (by norm_num) (by positivity)
  have h₅ := pow_le_of_le_one hp.le he'.2 (by decide : 10 ≠ 0)
  change Real.exp (C₀/e)^10*(J p e:ℝ)^(-deltaH p)*Real.log (2*J p e) ≤ e^10 at he
  linarith only [h₄,he,h₅,he''.2,
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2:ℝ)^(-deltaH p))]


theorem separated_of_gap (hh : 1/2 < p.h) (hB : 1 ≤ p.B) (hg : 10*C₀ < p.B*deltaH p) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Separated p C₀ e := by
  have hb := zero_le_one.trans hB
  filter_upwards [positive_power_budget (3+p.B) 11 (sub_pos.mpr hg),
    Ioc_mem_nhdsGT zero_lt_one] with e h he
  have hp := he.1
  have hl := log_two_J p hb hp
  have hd := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (J_lower p e)
    (neg_nonpos.mpr (deltaH_pos p hh).le)
  change Real.exp (C₀/e)^10*(J p e:ℝ)^(-deltaH p)*Real.log (2*J p e) ≤ e^10
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
    hl.2 hl.1 (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_mul,← Real.exp_add,
    show (10:ℕ)*(C₀/e)+p.B/e * -deltaH p = -((p.B*deltaH p-10*C₀)/e) by push_cast; ring,
    Real.exp_neg,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ e^10))
  rw [Real.rpow_neg hp.le,show e^((11:ℝ)) = e^11 by norm_cast]
  field_simp
  linarith [he.2]

theorem Separated.reserve (hh : 1/2 < p.h) (hB : 1 ≤ p.B)
    (hs : ∀ᶠ e in 𝓝[>] (0:ℝ), Separated p C₀ e) (T : ℝ) :
    ∃ C₁ > C₀, ∀ᶠ e in 𝓝[>] (0:ℝ), Separated p C₁ e ∧
      T*Real.exp (C₀/e) ≤ Real.exp (C₁/e) := by
  have h := separation_gap hh hB hs
  obtain ⟨C₁,hc,hc'⟩ := exists_between (by linarith : C₀ < p.B*deltaH p/10)
  refine ⟨C₁,hc,?_⟩
  filter_upwards [separated_of_gap hh hB (by linarith : 10*C₁ < p.B*deltaH p),
    positive_const_budget T (sub_pos.mpr hc)] with e he ht
  refine ⟨he,(mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans_eq ?_⟩
  rw [← Real.exp_add,← add_div,sub_add_cancel]


end FoldManifolds
