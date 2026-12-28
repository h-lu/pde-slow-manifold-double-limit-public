module
public import Solution.Orders.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Errors from the missing rows, including their initial data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}

def rowLoss (p : Data) (l : ℕ) (b C : ℝ) := 1 + inverseScale p * compositionBound p b C l

theorem rowLoss_one (hL : 0 < p.L) : 1 ≤ rowLoss p l b C :=
  le_add_of_nonneg_right (mul_nonneg (inverseScale_pos hL).le (Real.sqrt_nonneg _))

theorem missed_zero (hs : s ≤ p.h) (hx : P n x = x) : missed p n s x = 0 := by
  rw [missed,hx,sub_self,lower_zero _ hs,norm_zero]

theorem Diffusion.missed_bound (h : Diffusion (fun j => η*μ p j) 0 u f g)
    (hL : 0 < p.L) (hs : s ∈ Icc (-p.h) p.h) (hη : 0 < η)
    (hr : n = m ∨ 0 < n ∧ (n:ℝ)^(s-p.h-2) ≤ Δ)
    (h₀ : missed p n s (f 0) ≤ Δ) (hp : P m (f t) = f t)
    (hg : ∀ t ∈ Icc 0 u, ‖g t‖ ≤ η*compositionBound p b C l)
    (ht : t ∈ Icc 0 u) : missed p n s (f t) ≤ rowLoss p l b C*Δ := by
  have hi : 0 ≤ Δ := (norm_nonneg _).trans h₀
  rcases hr with rfl | ⟨hn,hN⟩
  · rw [missed_zero hs.2 hp]
    exact mul_nonneg (zero_le_one.trans (rowLoss_one hL)) hi
  have hc : 0 ≤ compositionBound p b C l := Real.sqrt_nonneg _
  refine (h.omitted hL hs hn hη hc hg ht).trans ?_
  unfold missed at h₀
  rw [rowLoss,add_mul,one_mul]
  exact add_le_add h₀ ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN
    (inverseScale_pos hL).le) hc).trans_eq (mul_right_comm _ _ _))

namespace OrderPair
variable (o : OrderPair p n m l K b C e u v r a s Δ Y Z) (h : ForceJets p l K b C M)
include o h

theorem missed_fast (ht : t ∈ Icc 0 v) :
    missed p n s (Z t).fst ≤ rowLoss p l b C*Δ := by
  have hf : Diffusion (fun j => 1*μ p j) 0 v (fastPath Z) (fastInput p m e ∘ Z) := by
    simpa only [one_mul] using o.high.heat_fast
  have hi := (o.low.physical.retained (left_mem_Icc.mpr o.low.heat.order)).1
  refine hf.missed_bound h.length o.order one_pos o.ranks ((missed_input o.order.2 hi _).trans
    ((observed_components p s _ _).1.trans o.input)) (o.high.physical.retained ht).1 ?_ ht
  intro t ht
  rw [one_mul]
  exact (norm_P_le _ _).trans (composeX_bound h.order h.length h.alg h.budget.scalar.1.restrict
    h.jets (o.high.region _ ht))

theorem missed_slow (ht : t ∈ Icc 0 v) :
    missed p n s (wavePath Z t) ≤ rowLoss p l b C*Δ := by
  have h₁ := left_mem_Icc.mpr o.low.heat.order
  have h₂ := left_mem_Icc.mpr o.high.heat.order
  have hi : P n (wavePath Y 0) = wavePath Y 0 := by
    rw [wavePath,← Q_retained,(o.low.physical.retained h₁).2]
  have hj : P m (wavePath Z t) = wavePath Z t := by
    rw [wavePath,← Q_retained,(o.high.physical.retained ht).2]
  refine o.high.heat.missed_bound h.length o.order o.high.rate o.ranks
    ((missed_input o.order.2 hi _).trans ?_) hj ?_ ht
  · rw [o.clock_eq h₁ h₂]; exact (observed_components p s _ _).2.trans o.input
  intro t ht
  rw [feedPath,norm_smul,Real.norm_of_nonneg o.high.rate.le]
  exact mul_le_mul_of_nonneg_left ((norm_Q_le _).trans ((norm_P_le _ _).trans
    (composeX_bound h.order h.length h.alg h.budget.scalar.2.restrict
      h.jets (o.high.region _ ht)))) o.high.rate.le

theorem measure_fast (ht : t ∈ Icc 0 u) (hτ : τ ∈ Icc 0 v) :
    ‖lower p s ((Y t).fst-(Z τ).fst)‖ ≤ ‖seen p n s ((Y t).fst-(Z τ).fst)‖ + rowLoss p l b C*Δ :=
  (seen_split o.order.2 (o.low.physical.retained ht).1 _).trans
    (add_le_add le_rfl (o.missed_fast h hτ))

theorem measure_slow (ht : t ∈ Icc 0 u) (ht' : t ∈ Icc 0 v) :
    ‖lower p s ((Y t).snd-(Z t).snd)‖ ≤ ‖slowDiff p n s Y Z t‖ + rowLoss p l b C*Δ := by
  have hi : P n (wavePath Y t) = wavePath Y t := by
    rw [wavePath,← Q_retained,(o.low.physical.retained ht).2]
  rw [← o.clock_eq ht ht']
  exact (seen_split o.order.2 hi _).trans (add_le_add le_rfl (o.missed_slow h ht'))

theorem measured (ht : t ∈ Icc 0 u) (ht' : t ∈ Icc 0 v) :
    ‖obs p s (Y t-Z t)‖ ≤ ‖fastDiff p n s Y Z t‖+‖slowDiff p n s Y Z t‖+2*rowLoss p l b C*Δ :=
  (observed_sum _ _ _ _).trans ((add_le_add (o.measure_fast h ht ht') (o.measure_slow h ht ht')).trans_eq
    (by unfold fastDiff; ring))

end OrderPair

end FoldManifolds

