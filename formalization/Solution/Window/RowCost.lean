module
public import Solution.Window.RowDerivative
public import Solution.Window.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An explicit budget for the exceptional fast row in either time direction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {a b x y C D₀ e C₀ : ℝ} {l : ℕ} {K : NNReal}

theorem directed_integral {f : ℝ → ℝ} {d : ℝ}
    (hh : ContinuousOn f (Icc a b)) (hf : ∀ t ∈ Icc a b, ‖f t‖ ≤ C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hd : if 0 ≤ d then x ≤ y else y ≤ x) :
    IntervalIntegrable (fun t => f t - d) volume x y ∧
    (∫ t in x..y, (f t - d)) ≤ C*|y-x| := by
  have hi := uIcc_subset_Icc hx hy
  have hc := (hh.mono hi).intervalIntegrable (μ := volume)
  have hv : 0 ≤ (y-x)*d := by
    split at hd
    · next h => exact mul_nonneg (sub_nonneg.mpr hd) h
    · next h => exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hd) (le_of_not_ge h)
  refine ⟨hc.sub intervalIntegrable_const,?_⟩
  rw [intervalIntegral.integral_sub hc intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul]
  exact (sub_le_self _ hv).trans ((le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      fun _ ht => hf _ (hi (uIoc_subset_uIcc ht))))

theorem construction_duration (hh : 1/2 < p.h) (he : e ∈ Ioc 0 p.b)
    (hx : x ∈ Icc (past p e) (last p e)) (hy : y ∈ Icc (past p e) (last p e)) :
    |y-x| ≤ 4*p.b/e := by
  have ht : |y-x| ≤ last p e - past p e :=
    abs_sub_le_iff.mpr ⟨sub_le_sub hy.2 hx.1,sub_le_sub hx.2 hy.1⟩
  refine ht.trans ?_
  rw [last,div_sub' he.1.ne',div_le_div_iff_of_pos_right he.1]
  nlinarith [mul_le_mul_of_nonneg_right (past_bounds p hh e).1 he.1.le,he.2]

def rowExponent (b C : ℝ) (K : NNReal) := C*(1+4*(K:ℝ))*(4*b)

theorem rowExponent_pos (hb : 0 < b) (hC : 0 < C) (K : NNReal) :
    0 < rowExponent b C K := by unfold rowExponent; positivity

theorem row_cost_of_budget (hh : 1/2 < p.h) (hL : 0 < p.L)
    (ha : AlgebraBound p C) (hχ : Cutoff p.χ) (hK : ProfileBound p.χ K)
    (hd : 0 < p.d) (hl : 1 ≤ l) (hR : Budget l b D₀ p.R)
    (hs : 2*p.b + C*(2*p.d) ≤ b) (hC : rowExponent p.b D₀ K ≤ C₀)
    (he : e ∈ Ioc 0 p.b) (n : ℕ) (ζ : ℝ) : RowCost p n e (Real.exp (C₀/e)) ζ := by
  intro j hj k hk
  dsimp only
  intro _ Z hc hr x hx y hy hdir
  let I := Icc (past p e) (last p e)
  have hv (t : ℝ) (ht : t ∈ I) (w : E) (s : ℝ) :
      values p e (cutPoint p e t w) s ∈ closedBall 0 b :=
    mem_closedBall_zero_iff.mpr ((cutPoint_bound p hh hL ha hχ hd he ht w s).trans hs)
  let D := fun t => diagRow p n k e t (Z t)
  have hcont : ContinuousOn D I :=
    diagonal_along hh hL hχ hR hk hc hr fun t ht => hv t ht (Z t)
  have hb : ∀ t ∈ I, ‖D t‖ ≤ D₀*(1+4*(K:ℝ)) :=
    fun t ht => diagonal_bound hh hL hχ hR hk hl hK hd (hr t ht).1 (hv t ht)
  obtain ⟨hi,hi'⟩ := directed_integral hcont hb hx hy hdir
  refine ⟨D,fun t ht => diagonal_derivative hh hL hχ hR hk (hr t ht).1 (hv t ht (Z t)),hi,
    Real.exp_le_exp.mpr (hi'.trans ?_)⟩
  have hD := hR.2.1
  refine (mul_le_mul_of_nonneg_left (construction_duration hh he hx hy)
    (by positivity : 0 ≤ D₀*(1+4*(K:ℝ)))).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hC he.1.le


end FoldManifolds
