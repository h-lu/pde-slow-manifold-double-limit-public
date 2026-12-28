module
public import Solution.Mixed.Gate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The prescribed exponential starting index meets all mixed estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l j : ℕ} {K b C c e L : ℝ}

theorem absorb_inverse_power (B a : ℝ) (h : 1 ≤ c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), B * e^(-a) ≤ Real.exp (c/e) := by
  let n := Nat.ceil a
  have hh := (inverse_power_exp n).const_mul |B|
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1)),
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with e he he'
  have hp := he'.1
  have ht : 1 ≤ e⁻¹ := one_le_inv₀ hp |>.mpr he'.2
  calc
    _ ≤ |B| * e⁻¹^n := by
      rw [Real.rpow_neg hp.le,← Real.inv_rpow hp.le,← Real.rpow_natCast]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil _))
        (by positivity) (abs_nonneg _)
    _ ≤ Real.exp e⁻¹ := by
      rw [← mul_le_mul_iff_left₀ (Real.exp_pos (-e⁻¹)),← Real.exp_add,add_neg_cancel,Real.exp_zero,
        mul_assoc]
      exact he
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) h)

theorem absorb_remote (p : Data) (l : ℕ) (b C : ℝ) (h : 1 ≤ c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), remoteBase p l b C e ≤ Real.exp (c/e) := by
  filter_upwards [absorb_inverse_power (remoteBase p l b C 1) (p.h/2) h,
    self_mem_nhdsWithin] with e he hpos
  refine le_trans (le_of_eq ?_) he
  have hp : 0 < e := hpos
  have := μ_nonneg p 1
  unfold remoteBase
  rw [mul_one,show μ p 1 * e / 2 = μ p 1 / 2 * e by ring,
    Real.mul_rpow (by positivity) hp.le,neg_div]
  ring

theorem absorb_gap (p : Data) (h : 1 ≤ c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (μ p 1*e/4)⁻¹ ≤ Real.exp (c/e) := by
  filter_upwards [absorb_inverse_power (μ p 1/4)⁻¹ 1 h] with e he
  simpa only [Real.rpow_neg_one,show μ p 1*e/4 = μ p 1/4*e by ring,mul_inv] using he

def stepExponent (p : Data) (L : ℝ) := 1 + stepRate L*(3*p.b + 1)
def strongConstant (p : Data) (L : ℝ) := Real.exp (stepRate L*(3*p.b+1))

theorem width_decay (hh : 1/2 < p.h) (he : 0 < e) (hc : 1 ≤ c)
    (hB : (10*c+1)/deltaH p ≤ p.B) (hj : J p e ≤ j) :
    Real.exp (c/e)^5 * rowDecay p j ≤ 1 := by
  have hj' : 1 ≤ (J p e:ℝ) := by exact_mod_cast J_pos p e
  have hd : rowDecay p j ≤ (J p e:ℝ)^(-deltaH p) := by
    refine le_trans (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hj')
      (show (J p e:ℝ) ≤ j by exact_mod_cast hj)
      (show -min p.h 1 ≤ 0 from neg_nonpos.mpr (le_min (by linarith) zero_le_one))) ?_
    exact Real.rpow_le_rpow_of_exponent_le hj' (by unfold deltaH; linarith)
  have he' := Real.one_le_exp_iff.mpr (div_nonneg (zero_le_one.trans hc) he.le)
  exact (mul_le_mul (pow_le_pow_right₀ he' (show 5 ≤ 10 by decide)) hd
    (rowDecay_pos p ((J_pos p e).trans_le hj)).le (by positivity)).trans
      ((J_decay p he hh ((div_le_iff₀ (deltaH_pos p hh)).mp hB)).trans
        (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))))

theorem stepExponent_one (hb : 0 < p.b) (hl : 0 ≤ L) : 1 ≤ stepExponent p L :=
  le_add_of_nonneg_right (by unfold stepRate; positivity)

theorem step_time (hh : 1/2 < p.h) (hl : 0 ≤ L) (he : e ∈ Ioc 0 (1/16))
    (hc : stepExponent p L ≤ c) :
    Real.exp (stepRate L * timeSpan p e) ≤ Real.exp (c/e) ∧
    Real.exp (stepRate L * e * timeSpan p e) ≤ strongConstant p L := by
  have ht : timeSpan p e * e ≤ 3*p.b + 1 := by
    rw [timeSpan,last,sub_mul,div_mul_cancel₀ _ he.1.ne']
    linarith [he.2,mul_le_mul_of_nonneg_right (past_bounds p hh e).1 he.1.le]
  have hs := mul_le_mul_of_nonneg_left ht (show 0 ≤ stepRate L by unfold stepRate; positivity)
  unfold stepExponent at hc
  rw [strongConstant,Real.exp_le_exp,Real.exp_le_exp,le_div_iff₀ he.1]
  constructor <;> linarith

theorem CutDomain.eventual_gate (h : CutDomain p l K b C)
    (hc : stepExponent p (forceLip p l b C) ≤ c) (hB : (10*c+1)/deltaH p ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ j ≥ J p e,
      StepGate p e j (forceLip p l b C) (remoteBase p l b C e)
        (strongConstant p (forceLip p l b C)) (Real.exp (c/e)) := by
  let L := forceLip p l b C
  have h₁ := (stepExponent_one h.entry h.lip_nonneg).trans hc
  have ht := Real.tendsto_exp_atTop.comp (inv_exp_limit (zero_lt_one.trans_le h₁))
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16),
    ht.eventually (eventually_ge_atTop 16),ht.eventually (eventually_ge_atTop L),
    ht.eventually (eventually_ge_atTop (strongConstant p L)),
    absorb_remote p l b C h₁,absorb_gap p h₁] with e he hd hl hh hr hg
  intro j hj
  have htime := step_time h.order h.lip_nonneg he hc
  exact ⟨h.order,h.length,he,(J_pos p e).trans_le hj,h.entry,h.lip_nonneg,
    remoteBase_nonneg _ _ _ _ he.1,hd,hl,hr,hh,hg,htime.1,htime.2,
    width_decay h.order he.1 h₁ hB hj⟩


end FoldManifolds
