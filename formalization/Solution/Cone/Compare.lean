module
public import Solution.Regularity.Acceleration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of a vector parabolic equation with a scalar moving barrier
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {P₀ P₁ m m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}

theorem Diffusion.under (h : Diffusion ν τ u f g) (ha : 0 ≤ a) (hν : ∀ j, a ≤ ν j)
    (hm : TimeCurve τ u m m') (h₀ : ‖f τ‖ < m τ)
    (hg : ∀ t ∈ Icc τ u, ‖g t‖ ≤ a*m t+m' t) (ht : t ∈ Icc τ u) : ‖f t‖ < m t := by
  have hq : ContinuousOn (fun t => a*m t+m' t) (Icc τ u) :=
    (hm.value.const_mul _).add hm.speed
  have hh : Heat a τ u m (fun t => a*m t+m' t) :=
    heat_of_ode hm.value hq (fun s hs => by
      rw [neg_mul,neg_add_cancel_left]; exact hm.derive s hs)
  rw [h.integral (fun _ => ha.trans (hν _)) ht,hh t ht]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le
    ((fieldHeat_decay ha hν (sub_nonneg.mpr ht.1) _).trans_lt
      (mul_lt_mul_of_pos_left h₀ (Real.exp_pos _))) ?_)
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun r hr => ?_)
    (((show Continuous (fun r => Real.exp (-a*(t-r))) by fun_prop).continuousOn.mul
      (hq.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1)
  exact (fieldHeat_decay ha hν (sub_nonneg.mpr hr.2) _).trans (mul_le_mul_of_nonneg_left
    (hg _ (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hr))) (Real.exp_pos _).le)

theorem TimeCurve.above (h : TimeCurve τ u m m') (h₀ : c < m τ)
    (hg : ∀ t ∈ Icc τ u, 0 ≤ a*(m t-c)+m' t) (ht : t ∈ Icc τ u) : c < m t := by
  have hc : ContinuousOn (fun t => m t-c) (Icc τ u) := h.value.sub continuousOn_const
  have hh : Heat a τ u (fun t => m t-c) (fun t => a*(m t-c)+m' t) :=
    heat_of_ode hc ((hc.const_mul _).add h.speed) (fun s hs => by
      rw [neg_mul,neg_add_cancel_left]; exact (h.derive s hs).sub_const _)
  have hi := hh _ ht
  dsimp only at hi
  rw [← sub_pos,hi]
  refine add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (sub_pos.mpr h₀))
    (intervalIntegral.integral_nonneg ht.1 fun s hs => ?_)
  exact mul_nonneg (Real.exp_pos _).le (hg _ (Icc_subset_Icc_right ht.2 hs))

theorem TimeCurve.times (h : TimeCurve τ u m m') (c : ℝ) :
    TimeCurve τ u (fun t => c*m t) (fun t => c*m' t) :=
  ⟨h.value.const_mul _,h.speed.const_mul _,fun _ ht => (h.derive _ ht).const_mul _⟩

theorem cone_propagation (h : Diffusion ν τ u f g) (ha : 0 ≤ a) (hν : ∀ j, a ≤ ν j)
    (hm : TimeCurve τ u m m') (h₀ : c < m τ) (h₁ : ‖f τ‖ < d*m τ)
    (hg : ∀ t ∈ Icc τ u, c ≤ m t → ‖f t‖ ≤ d*m t →
      0 ≤ b*(m t-c)+m' t ∧ ‖g t‖ ≤ a*(d*m t)+d*m' t)
    (ht : t ∈ Icc τ u) : c < m t ∧ ‖f t‖ < d*m t := by
  let ϕ := fun s => max (c-m s) (‖f s‖-d*m s)
  have hc : ContinuousOn ϕ (Icc τ u) :=
    (continuousOn_const.sub hm.value).sup (h.cont.norm.sub (hm.value.const_mul _))
  have hi : ϕ τ < 0 := max_lt (sub_neg.mpr h₀) (sub_neg.mpr h₁)
  suffices ϕ t < 0 from ⟨sub_neg.mp (max_lt_iff.mp this).1,sub_neg.mp (max_lt_iff.mp this).2⟩
  by_contra! hh
  obtain ⟨s,hs,hf⟩ := exists_first (hc.mono (Icc_subset_Icc_right ht.2)) hi hh ht.1
  have hu := hs.2.trans ht.2
  have hj (r) (hr : r ∈ Icc τ s) : 0 ≤ b*(m r-c)+m' r ∧ ‖g r‖ ≤ a*(d*m r)+d*m' r := by
    obtain ⟨hx,hy⟩ := max_le_iff.mp (hf.closed_le hr)
    exact hg _ (Icc_subset_Icc_right hu hr) (sub_nonpos.mp hx) (sub_nonpos.mp hy)
  have he := right_mem_Icc.mpr hs.1.le
  have hp := hm.restrict le_rfl hu
  have hl := hp.above h₀ (fun r hr => (hj r hr).1) he
  have hu' := (h.restrict le_rfl hs.1.le hu).under ha hν (hp.times d) h₁
    (fun r hr => (hj r hr).2) he
  exact (show ϕ s < 0 from max_lt (sub_neg.mpr hl) (sub_neg.mpr hu')).ne hf.2.1

end FoldManifolds
