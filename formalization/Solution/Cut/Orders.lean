module
public import Solution.Cut.Point
public import Solution.Mixed.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One weak factor in a two-field differential
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s i t e : ℝ} {n j l k : ℕ} {x y : E} {z a : ℝ × E} {F : Scalar}
variable {a₁ a₂ : ℝ}

structure WeakOrders (p : Data) (i a₁ a₂ : ℝ) : Prop where
  output : i ∈ Icc (-p.h) p.h
  split : a₁ = i ∧ a₂ = p.h ∨ a₁ = p.h ∧ a₂ = i

namespace WeakOrders
variable (h : WeakOrders p i a₁ a₂)
include h

theorem left : a₁ ∈ Icc (-p.h) p.h := by
  rcases h.split with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact h.output
  · exact ⟨h.output.1.trans h.output.2,le_rfl⟩

theorem right : a₂ ∈ Icc (-p.h) p.h := by
  rcases h.split with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨h.output.1.trans h.output.2,le_rfl⟩
  · exact h.output

theorem sum : a₁+a₂-p.h = i := by rcases h.split with h|h <;> rw [h.1,h.2] <;> ring

theorem product (hh : 1/2 < p.h) (hL : 0 < p.L) (u v : X) :
    ‖lower p i (mulX p u v)‖ ≤ productScale p * ‖lower p a₁ u‖ * ‖lower p a₂ v‖ := by
  rcases h.split with ha|ha
  · rw [ha.1,ha.2,lower_self,mulX_comm,mul_right_comm]
    exact mulX_lower hh hL h.output _ _
  · rw [ha.1,ha.2,lower_self]
    exact mulX_lower hh hL h.output _ _

theorem cut_change (hχ : Cutoff p.χ) (hd : 0 < p.d) (hm : RadialBound p M)
    (e : ℝ) (x y : E) (z : ℝ × E) :
    ‖obs p i (cutDiff p e x z - cutDiff p e y z)‖ ≤
      2*cutSecond p M*‖obs p a₁ (x-y)‖*orderSize p a₂ z := by
  have hM := JetBounds.nn hm
  have h₀ : 0 ≤ cutSecond p M := by unfold cutSecond; positivity
  have hi (u v w : X) (hu : ‖lower p a₁ (u-v)‖ ≤ ‖obs p a₁ (x-y)‖)
      (hv : ‖lower p a₂ w‖ ≤ ‖obs p a₂ z.2‖) :
      ‖lower p i (cutD hχ hd u w - cutD hχ hd v w)‖ ≤
        cutSecond p M * ‖obs p a₁ (x-y)‖ * orderSize p a₂ z := by
    have hi' := cutD_weighted hχ hd hm h.left.2 h.right.2 u v w
    rw [h.sum] at hi'
    exact hi'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu h₀)
      (hv.trans (le_add_of_nonneg_left (abs_nonneg _))) (norm_nonneg _) (by positivity))
  rw [cutDiff_apply hχ hd,cutDiff_apply hχ hd,pt_sub,add_sub_add_left_eq_sub,two_mul,
    add_mul,add_mul]
  exact (pair_norm_le _).trans (add_le_add
    (hi _ _ _ (obs_fst_bound p a₁ (x-y)) (obs_fst_bound p a₂ z.2))
    (hi _ _ _ (obs_snd_bound p a₁ (x-y)) (obs_snd_bound p a₂ z.2)))

theorem reaction_change (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hl : p.h ≤ l) (hf : ScalarBudget (l+2) b C F)
    (hx : x ∈ fieldRegion K b e) (hy : y ∈ fieldRegion K b e) (v : E) :
    ‖lower p i (compositionD hh hL F e x v - compositionD hh hL F e y v)‖ ≤
      2 * productScale p * (compositionLip p b C l * ‖obs p a₁ (x-y)‖) * ‖obs p a₂ v‖ := by
  have H (d : BoxPoint) (hd : ‖d‖ = 1) (u : X) (hu : ‖lower p a₂ u‖ ≤ ‖obs p a₂ v‖) :
      ‖lower p i (mulX p (composeX p (partialScalar F d) e x -
          composeX p (partialScalar F d) e y) u)‖ ≤
        productScale p * (compositionLip p b C l * ‖obs p a₁ (x-y)‖) * ‖obs p a₂ v‖ := by
    have ht := composeX_lower hh hL ha (hf.partial hd) hl h.left hx hy
    have h₀ := productScale_nonneg p
    exact (h.product hh hL _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ht h₀)
      hu (norm_nonneg _) (mul_nonneg h₀ ((norm_nonneg _).trans ht)))
  rw [compositionD_apply,compositionD_apply,add_sub_add_comm,← mulX_sub_left hh hL,
    ← mulX_sub_left hh hL,lower_add p h.output.2,two_mul,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (H eU norm_eU _ (obs_fst_bound _ _ v))
    (H eV norm_eV _ (obs_snd_bound _ _ v)))

end WeakOrders

end FoldManifolds

