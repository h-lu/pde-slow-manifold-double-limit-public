module
public import Solution.Composition.FiniteNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd products with a finite derivative and an arbitrary continuous even factor
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {g : ℝ → ℝ} {j k l : ℕ} {S T : Finset ℕ} {i : ℝ}

/-- A finite set enough for all difference and sum coefficients in the test. -/
def interactions (S r : Finset ℕ) :=
  S.biUnion fun k => r.biUnion fun l => {k+l,beat k l}

theorem interactions_mem {r : Finset ℕ} (hk : k ∈ S) (hl : l ∈ r) :
    k+l ∈ interactions S r ∧ beat k l ∈ interactions S r :=
  ⟨Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_biUnion.mpr ⟨l,hl,by simp⟩⟩,
    Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_biUnion.mpr ⟨l,hl,by simp⟩⟩⟩

def interactionTerm (w x y z : X) (j k l : ℕ) :=
  if Resonant j k l then (|w j| + |w k| + |w l|)* |x j| * |y k| * |z l| else 0

variable (hh : 1/2 < p.h) (hL : 0 < p.L) (hi : i ∈ Icc (-p.h) p.h)
include hh hL hi

theorem odd_term (u c : ℕ → ℝ) (z : X) (hj : j ∈ T) (hk : k ∈ S) (l : ℕ) :
    (q p l)^(i/2)* |c k| * (if Resonant j k l then |u j| else 0)* |z l| ≤
      (4:ℝ)^(p.h/2) * interactionTerm (weights p) (weighted p p.h T u)
        (weighted p i S c) z j k l := by
  by_cases h : Resonant j k l
  · have hq := Real.rpow_pos_of_pos (q_pos p j) (p.h/2)
    have hr := Real.rpow_pos_of_pos (q_pos p k) (i/2)
    have hm := tri_weight_le p hh hL hi h
    rw [neg_div,Real.rpow_neg (q_pos _ _).le] at hm
    rw [ite_eq_left h, interactionTerm,ite_eq_left h,weighted_abs p _ _ hj,weighted_abs p _ _ hk]
    apply le_trans _ (le_of_eq (show ((4:ℝ)^(p.h/2)*
      (|weights p j|+|weights p k|+|weights p l|)) *
      ((q p j)^(p.h/2) * |u j| * ((q p k)^(i/2) * |c k|) * |z l|) = _ by ring))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm (by positivity))
    field_simp
  · simp [interactionTerm,h]

theorem odd_pair (hg : ContinuousOn g (spatial p)) (c : ℕ → ℝ) (z : X)
    (hk : k ∈ S) (hs : k+l ∈ T) (hd : beat k l ∈ T) :
    (q p l)^(i/2)*(c k*oddInteraction p g k l)*z l ≤
      (4*(4:ℝ)^(p.h/2))*∑ j ∈ T,
      interactionTerm (weights p) (weighted p p.h T (scalarMode p g)) (weighted p i S c) z j k l := by
  have hl := Real.rpow_pos_of_pos (q_pos p l) (i/2)
  refine (le_abs_self _).trans ?_
  simp only [abs_mul,abs_of_pos hl]
  have hm := oddInteraction_bound hL hg hs hd
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
    (abs_nonneg _)).trans ?_
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  apply le_trans _ ((mul_le_mul_of_nonneg_left (odd_term hh hL hi (scalarMode p g) c z hj hk l)
    (by norm_num : (0:ℝ) ≤ 4)).trans (le_of_eq (by ring)))
  exact le_of_eq (by ring)

theorem odd_multiplier (hg : ContinuousOn g (spatial p)) (S r : Finset ℕ) (c : ℕ → ℝ) :
    energySum p i r (analysisRow p (sine p) (fun s => g s * fourierSum (sine p) S c s)) ≤
      (productScale p)^2 * energySum p p.h (interactions S r) (scalarMode p g) *
      energySum p i S c := by
  let T := interactions S r
  let x := weighted p p.h T (scalarMode p g)
  let y := weighted p i S c
  have hp := productScale_nonneg p
  rw [← weighted_norm p p.h,← weighted_norm p i S,← mul_pow,← mul_pow]
  apply finite_dual p (by positivity)
  intro z
  have ht := triSum_all T S r (weights p) x y z
  simp_rw [odd_product_formula hL hg S c, Finset.mul_sum,Finset.sum_mul]
  have hsum := Finset.sum_le_sum (s := r) fun l hl =>
    Finset.sum_le_sum (s := S) fun k hk =>
      odd_pair hh hL hi hg c z hk (interactions_mem hk hl).1 (interactions_mem hk hl).2
  apply hsum.trans
  simp only [← Finset.mul_sum]
  have he : (∑ l ∈ r, ∑ k ∈ S, ∑ j ∈ T,
      interactionTerm (weights p) x y z j k l) =
      ∑ j ∈ T, ∑ k ∈ S, ∑ l ∈ r, interactionTerm (weights p) x y z j k l := by
    rw [Finset.sum_comm]
    conv_lhs => enter [2,k]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  change 4*(4:ℝ)^(p.h/2) * (∑ l ∈ r, ∑ k ∈ S, ∑ j ∈ T,
    interactionTerm (weights p) x y z j k l) ≤ productScale p * ‖x‖ * ‖y‖ * ‖z‖
  rw [he]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*(4:ℝ)^(p.h/2))).trans ?_
  unfold productScale
  nlinarith [show 0 ≤ (4:ℝ)^(p.h/2)*‖weights p‖*‖x‖*‖y‖*‖z‖ by positivity]


end FoldManifolds
