module
public import Solution.Spectral.Bessel
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation by positive combinations of truncated linear weights
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {h : ℝ}

theorem q_strict (hL : 0 < p.L) : StrictMono (q p) := by
  intro j k hjk
  have hc := μ_pos p hL (show 0 < 1 by decide)
  have ht : (j:ℝ) < (k:ℝ) := by exact_mod_cast hjk
  rw [q,q,μ_eq_mul_sq,μ_eq_mul_sq p k]
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (by nlinarith [show 0 ≤ (j:ℝ) by positivity]) hc) _

/-- No dyadic losses are required. Only finite sums occur in the interpolation. -/
theorem min_weight_concave {Q : ℕ → ℝ} (hm : StrictMono Q) (hq : ∀ j, 0 < Q j)
    (hh : h ∈ Ioc 0 1) (S : Finset ℕ) (z : ℕ → ℝ)
    (hz : ∀ n, ∑ j ∈ S, min (Q j) (Q n) * z j ≤ 0) (n : ℕ) :
    ∀ b : ℝ, (∀ x ∈ Ico 0 (Q n), b*(Q n-x) ≤ Q n^h-x^h) →
      ∑ j ∈ S, ((min (Q j) (Q n))^h - b*min (Q j) (Q n)) * z j ≤ 0 := by
  induction n with
  | zero =>
    intro b hb
    have he (j : ℕ) : min (Q j) (Q 0) = Q 0 := min_eq_right (hm.monotone (Nat.zero_le _))
    have h₀ := hb 0 ⟨le_rfl,hq 0⟩
    rw [Real.zero_rpow hh.1.ne',sub_zero,sub_zero] at h₀
    have hz₀ := hz 0
    simp only [he,← Finset.mul_sum] at hz₀ ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₀)
      (nonpos_of_mul_nonpos_right hz₀ (hq 0))
  | succ n ih =>
    intro b hb
    have hl := hm (Nat.lt_succ_self n)
    let r := (Q (n+1)^h - Q n^h)/(Q (n+1) - Q n)
    have hr : r*(Q (n+1) - Q n) = Q (n+1)^h - Q n^h :=
      div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
    have hbr : b ≤ r := (le_div_iff₀ (sub_pos.mpr hl)).mpr (hb (Q n) ⟨(hq n).le,hl⟩)
    have h₀ := ih r fun x hx => (le_div_iff₀ (sub_pos.mpr hx.2)).mp
      ((Real.concaveOn_rpow hh.1.le hh.2).slope_anti_adjacent
        (mem_Ici.mpr hx.1) (mem_Ici.mpr (hq (n+1)).le) hx.2 hl)
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbr) (hz (n+1))
    refine le_trans (le_of_eq ?_) (add_nonpos h₀ h₁)
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_or_gt j n with hj|hj
    · rw [min_eq_left (hm.monotone hj), min_eq_left (hm.monotone (Nat.le_succ_of_le hj))]
      ring
    · rw [min_eq_right (hm.monotone (Nat.le_of_lt hj)),min_eq_right (hm.monotone hj)]
      linear_combination -(z j) * hr

theorem min_weight_power {Q : ℕ → ℝ} (hm : StrictMono Q) (hq : ∀ j, 0 < Q j)
    (hh : h ∈ Ioc 0 1) (S : Finset ℕ) (z : ℕ → ℝ)
    (hz : ∀ n, ∑ j ∈ S, min (Q j) (Q n) * z j ≤ 0) :
    ∑ j ∈ S, (Q j)^h * z j ≤ 0 := by
  let m := S.sup id
  have ht := min_weight_concave hm hq hh S z hz m 0 fun _ hx => by
    rw [zero_mul]
    exact sub_nonneg.mpr (Real.rpow_le_rpow hx.1 hx.2.le hh.1.le)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) ht
  rw [min_eq_left (hm.monotone (show j ≤ m from Finset.le_sup (f := id) hj)),zero_mul,sub_zero]

theorem min_weight_comparison (hL : 0 < p.L) (hh : h ∈ Ioc 0 1)
    (S : Finset ℕ) (x y : ℕ → ℝ) {C : ℝ}
    (hxy : ∀ n, ∑ j ∈ S, min (q p j) (q p n) * x j ≤
      C * ∑ j ∈ S, min (q p j) (q p n) * y j) :
    ∑ j ∈ S, q p j ^ h * x j ≤ C * ∑ j ∈ S, q p j ^ h * y j := by
  have he (w : ℕ → ℝ) :
      ∑ j ∈ S, w j * (x j - C*y j) =
      (∑ j ∈ S, w j * x j) - C * ∑ j ∈ S, w j * y j := by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm (w _) C]
  rw [← sub_nonpos,← he (fun j => q p j^h)]
  exact min_weight_power (q_strict hL) (q_pos p) hh S _ fun n => by
    rw [he (fun j => min (q p j) (q p n))]
    exact sub_nonpos.mpr (hxy n)


end FoldManifolds

