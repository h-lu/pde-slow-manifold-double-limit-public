module
public import Solution.Composition.Higher
public import Solution.Dynamics.Values
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform control of the arguments of the scalar reactions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K C b e : ℝ} {F : Scalar} {l : ℕ} {x : E}

theorem energySum_coeff (p : Data) (u : X) (S : Finset ℕ) :
    energySum p p.h S (coeff p u) ≤ ‖u‖^2 := by
  have h := hasSum_lower p le_rfl u
  rw [lower_self] at h
  exact (h.summable.sum_le_tsum S (fun j _ =>
    mul_nonneg (Real.rpow_pos_of_pos (q_pos p j) _).le (sq_nonneg _))).trans_eq h.tsum_eq

theorem weighted_poly (p : Data) (S : Finset ℕ) (c : ℕ → ℝ) (s : ℝ) :
    field p (weighted p p.h S c) s = poly p S c s := by
  rw [field,tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeff,weighted_of_mem p _ _ hj,← mul_assoc,← Real.rpow_add (q_pos p j)]
    simp [neg_div]
  · intro j hj
    simp [coeff,weighted_apply,hj]

theorem poly_abs (ha : AlgebraBound p K) (u : X) (S : Finset ℕ) (s : ℝ) :
    |poly p S (coeff p u) s| ≤ K*‖u‖ := by
  rw [← weighted_poly]
  apply (ha.2.1 _ _).trans (mul_le_mul_of_nonneg_left _ (zero_le_one.trans ha.1))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [weighted_norm]
  exact energySum_coeff p u S

def FieldBox (K b e : ℝ) (x : E) : Prop :=
  K*‖x.fst‖ ≤ b ∧ K*‖x.snd‖ ≤ b ∧ |e| ≤ b

theorem FieldBox.polys (hx : FieldBox K b e x) (ha : AlgebraBound p K) (S : Finset ℕ) :
    ValidPolys p S (coeff p x.fst) (coeff p x.snd) e b := by
  intro T _ s _
  simp only [pairPoly,mem_closedBall,dist_zero_right,Prod.norm_mk,Real.norm_eq_abs,max_le_iff]
  exact ⟨(poly_abs ha _ _ _).trans hx.1,(poly_abs ha _ _ _).trans hx.2.1,hx.2.2⟩

theorem FieldBox.mem (hx : FieldBox K b e x) (ha : AlgebraBound p K) (s : ℝ) :
    values p e x s ∈ closedBall 0 b := by
  simp only [values,mem_closedBall,dist_zero_right,Prod.norm_mk,Real.norm_eq_abs,max_le_iff]
  exact ⟨(ha.2.1 _ _).trans hx.1,(ha.2.1 _ _).trans hx.2.1,hx.2.2⟩

theorem FieldBox.continuous (hx : FieldBox K b e x) (ha : AlgebraBound p K)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (hf : ScalarBudget l b C F) :
    Continuous (atField p F e x) :=
  continuous_iff_continuousAt.mpr fun s => (hf.2 _ (hx.mem ha s)).1.continuousAt.comp
    (values_at_continuous hh hL e x).continuousAt

theorem sumEnergy_coeff (p : Data) (x : E) (S : Finset ℕ) :
    sumEnergy p p.h S (coeff p x.fst) (coeff p x.snd) ≤ ‖x‖^2 := by
  rw [sumEnergy_eq, WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (energySum_coeff _ _ _) (energySum_coeff _ _ _)


end FoldManifolds
