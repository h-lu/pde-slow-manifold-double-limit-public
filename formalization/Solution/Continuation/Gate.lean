module
public import Solution.Continuation.AllRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical conditions with a separate cost for the fast diagonal
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

structure BandGate (p : Data) (e : ℝ) (j : ℕ) (L R H D : ℝ) : Prop where
  order : 1/2 < p.h
  length : 0 < p.L
  parameter : e ∈ Ioc 0 (1/16)
  row : 0 < j
  entry : 0 < p.b
  lip : 0 ≤ L
  remote : 0 ≤ R
  large : 16 ≤ D
  lip_le : L ≤ D
  remote_le : R ≤ D
  uniform : H ≤ D
  inv : (μ p 1*e/4)⁻¹ ≤ D
  slow : Real.exp (stepRate L * e * timeSpan p e) ≤ H
  span_le : timeSpan p e ≤ D
  small : D^32 * rowDecay p j ≤ 1

namespace BandGate
variable {p : Data} {j : ℕ} {e L R H D τ t : ℝ} (h : BandGate p e j L R H D)
include h

theorem pos : 0 < D := by linarith [h.large]
theorem one : 1 ≤ D := by linarith [h.large]
theorem rate : 0 < stepRate L := by unfold stepRate; linarith [h.lip]
theorem ep : 0 < e := h.parameter.1
theorem gap : 0 < bandWidth p e j := bandWidth_pos h.length h.ep h.row
theorem span : past p e ≤ last p e := by
  have hb := h.entry
  have he := h.ep
  exact (past_bounds p h.order e).2.le.trans (by unfold last; positivity)

theorem observe (hτ : τ ∈ Icc 0 (horizon p e)) : τ ∈ stepInterval p e := by
  refine ⟨(past_bounds p h.order e).2.le.trans hτ.1,hτ.2.trans ?_⟩
  have he := h.ep
  unfold horizon last
  field_simp
  linarith [h.entry]

theorem weight_slow (hτ : τ ∈ stepInterval p e) (ht : t ∈ stepInterval p e) :
    slowWeight e L τ t ∈ Icc 1 H :=
  ⟨expDistance_one (mul_pos h.rate h.ep).le _ _,
    (expDistance_bound (mul_pos h.rate h.ep).le hτ ht).trans h.slow⟩

theorem H_one : 1 ≤ H :=
  ((h.weight_slow (left_mem_Icc.mpr h.span) (left_mem_Icc.mpr h.span)).1).trans
    (h.weight_slow (left_mem_Icc.mpr h.span) (left_mem_Icc.mpr h.span)).2


theorem pow_mono {u : ℝ} (hu : 0 ≤ u) {n m : ℕ} (hn : n ≤ m) : D^n*u ≤ D^m*u :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one hn) hu

theorem pow_budget {c u : ℝ} (hc : c ≤ 16)
    (hu : 0 ≤ u) (n : ℕ) : c * (D^n*u) ≤ D^(n+1)*u := by
  have := h.pos
  exact (mul_le_mul_of_nonneg_right (hc.trans h.large) (by positivity : 0 ≤ D^n*u)).trans_eq
    (by rw [pow_succ]; ring)

theorem raise {n : ℕ} (hn : 1 ≤ n) : D ≤ D^n := by
  simpa using pow_le_pow_right₀ h.one hn

theorem scale_area {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    timeSpan p e * (L*(D^n*u)) ≤ D^(n+2)*u := by
  have := h.pos
  refine (mul_le_mul h.span_le (mul_le_mul_of_nonneg_right h.lip_le
    (by positivity : 0 ≤ D^n*u)) (mul_nonneg h.lip (by positivity)) h.pos.le).trans_eq ?_
  ring

end BandGate

end FoldManifolds

