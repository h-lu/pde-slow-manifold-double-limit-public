module
public import Solution.Mixed.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical conditions for the weighted three-part estimate
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def stepRate (L : ℝ) := 16*(L+1)
def timeSpan (p : Data) (e : ℝ) := last p e - past p e
abbrev stepInterval (p : Data) (e : ℝ) := Icc (past p e) (last p e)
def edgeFast (p : Data) (e : ℝ) (j k : ℕ) := edge (past p e) (last p e) (fastGap p e j k)

/-- H is uniform as the parameter goes to zero. D may grow exponentially. -/
structure StepGate (p : Data) (e : ℝ) (j : ℕ) (L R H D : ℝ) : Prop where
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
  fast : Real.exp (stepRate L * timeSpan p e) ≤ D
  slow : Real.exp (stepRate L * e * timeSpan p e) ≤ H
  small : D^5 * rowDecay p j ≤ 1

def slowWeight (e L τ t : ℝ) := expDistance (stepRate L*e) τ t
def fastWeight (p : Data) (e : ℝ) (j : ℕ) (L D : ℝ) (k : ℕ) (t : ℝ) :=
  D^4 * rowDecay p j * expDistance (stepRate L) (edgeFast p e j k) t
def otherWeight (D : ℝ) (j : ℕ) := D^4 * (j:ℝ)⁻¹

namespace StepGate
variable {p : Data} {j : ℕ} {e L R H D τ t : ℝ} (h : StepGate p e j L R H D)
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

theorem weight_fast (ht : t ∈ stepInterval p e) (k : ℕ) :
    fastWeight p e j L D k t ∈ Icc (D^4 * rowDecay p j) (D^5 * rowDecay p j) := by
  have hp := rowDecay_pos p h.row
  refine ⟨le_mul_of_one_le_right (by positivity) (expDistance_one h.rate.le _ _),?_⟩
  exact (mul_le_mul_of_nonneg_left
    ((expDistance_bound h.rate.le (edge_mem h.span (fastGap p e j k)) ht).trans h.fast)
    (by positivity : 0 ≤ D^4 * rowDecay p j)).trans_eq (by ring)

theorem weight_other : otherWeight D j ∈ Ioc 0 (D^4 * rowDecay p j) := by
  have := h.row
  have := h.pos
  exact ⟨by unfold otherWeight; positivity,
    mul_le_mul_of_nonneg_left (inv_le_rowDecay p h.row) (by positivity)⟩

theorem weight_common : D^4 * rowDecay p j ≤ D^5 * rowDecay p j :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide)) (rowDecay_pos _ h.row).le

theorem other_small : otherWeight D j ≤ 1 :=
  h.weight_other.2.trans (h.weight_common.trans h.small)

theorem fast_small (ht : t ∈ stepInterval p e) (k : ℕ) :
    fastWeight p e j L D k t ≤ 1 := (h.weight_fast ht k).2.trans h.small

theorem other_fast (ht : t ∈ stepInterval p e) (k : ℕ) :
    otherWeight D j ≤ fastWeight p e j L D k t :=
  h.weight_other.2.trans (h.weight_fast ht k).1

theorem expected_remote (ht : t ∈ stepInterval p e) (k : ℕ) :
    R * rowDecay p j * H ≤ fastWeight p e j L D k t := by
  have hr : R*H ≤ D^4 :=
    (mul_le_mul h.remote_le h.uniform (zero_le_one.trans h.H_one) h.pos.le).trans
      ((sq D).symm.le.trans (pow_le_pow_right₀ h.one (by decide)))
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hr (rowDecay_pos p h.row).le).trans (h.weight_fast ht k).1

end StepGate


end FoldManifolds
