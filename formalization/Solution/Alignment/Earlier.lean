module
public import Solution.Alignment.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evaluation at the earlier of two equal-mean hitting times
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}

theorem TimeChange.earlier (h : TimeChange a b c d φ) :
    TimeChange a b (min a c) (min b d) (FoldManifolds.earlier φ) :=
  ⟨h.order,continuousOn_id.inf h.cont,fun _ hx _ hy hxy => min_lt_min hxy (h.mono hx hy hxy),
    by rw [FoldManifolds.earlier,h.left],by rw [FoldManifolds.earlier,h.right]⟩

theorem seen_ordered (hs : s ≤ p.h) (x y x' y' : X) (n : ℕ) :
    ‖seen p n s (x-y)‖ ≤ ‖seen p n s (x'-y')‖ + (‖x-x'‖+‖y-y'‖) := by
  refine (norm_le_norm_sub_add _ (seen p n s (x'-y'))).trans ?_
  rw [add_comm _ (‖seen p n s (x'-y')‖)]
  refine add_le_add le_rfl ?_
  rw [← seen_sub hs,sub_sub_sub_comm]
  exact (seen_le hs n _).trans (norm_sub_le _ _)

theorem min_times (e a b : ℝ) :
    |e*(min a b-a)| + |e*(min a b-b)| = |e*(b-a)| := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,sub_self,mul_zero,abs_zero,zero_add,abs_mul,abs_sub_comm,← abs_mul]
  · rw [min_eq_right h,sub_self,mul_zero,abs_zero,add_zero]

namespace Aligned
variable (h : Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ)
include h

theorem early_start : 3*a/e ≤ min τ τ' := le_min h.start h.start'

theorem early (hv : v ∈ Icc τ t) : earlier φ v ∈ Icc (3*a/e) (min u u') :=
  Icc_subset_Icc h.early_start (min_le_min h.first.exit.2.le h.second.exit.2.le)
    (h.change.earlier.maps hv)

theorem early_left (hv : v ∈ Icc τ t) : earlier φ v ∈ Icc (3*a/e) u :=
  Icc_subset_Icc_right (min_le_left _ _) (h.early hv)

theorem early_right (hv : v ∈ Icc τ t) : earlier φ v ∈ Icc (3*a/e) u' :=
  Icc_subset_Icc_right (min_le_right _ _) (h.early hv)

theorem early_wave (hv : v ∈ Icc τ t) (hh : speedBound p q.l q.b q.C a r ≤ 1) :
    ‖lower p s ((Y v).snd-(Z (φ v)).snd)‖ ≤
      ‖slowDiff p n s Y Z (earlier φ v)‖ + rowLoss p q.l q.b q.C*Δ+2*|timeSlip e φ v| := by
  let w := earlier φ v
  have h₁ := h.early_left hv
  have h₂ := h.early_right hv
  have hc := h.pair.measure_slow q.domain (Icc_subset_Icc_left h.first.positive_start.le h₁)
    (Icc_subset_Icc_left h.second.positive_start.le h₂)
  have hi := h.first.slow_band hh (h.main hv) h₁
  have hj := h.second.slow_band hh (h.other hv) h₂
  rw [norm_sub_rev] at hi hj
  refine (norm_le_norm_sub_add _ (lower p s ((Y w).snd-(Z w).snd))).trans ?_
  rw [add_comm _ (‖lower _ _ _‖)]
  refine add_le_add hc ?_
  rw [← lower_sub p h.pair.order.2,sub_sub_sub_comm]
  refine (norm_lower_le _ h.pair.order.2 _).trans ((norm_sub_le _ _).trans ?_)
  exact (add_le_add hi hj).trans_eq (by rw [← mul_add,earlier,min_times]; rfl)

theorem early_mean (hv : v ∈ Icc τ t) :
    max (aMean (Y (earlier φ v))) (aMean (Z (earlier φ v))) = aMean (Y v) := by
  have hy := h.first.rise.change.mono.monotoneOn (h.early_left hv) (h.main hv) (min_le_left _ _)
  have hz := h.second.rise.change.mono.monotoneOn (h.early_right hv) (h.other hv) (min_le_right _ _)
  refine le_antisymm (max_le hy (hz.trans_eq (h.equal v hv).symm)) ?_
  rcases le_total v (φ v) with he|he
  · rw [earlier,min_eq_left he]; exact le_max_left _ _
  · rw [earlier,min_eq_right he,h.equal _ hv]; exact le_max_right _ _

theorem early_fast (hv : v ∈ Icc τ t) (hι : ι ≤ 1) :
    ‖fastDiff p n s Y Z (earlier φ v)‖ ≤ ‖fastDiff p n s Y (Z ∘ φ) v‖ +
      2*|aMean (Y (earlier φ v))-aMean (Z (earlier φ v))| := by
  refine (seen_ordered h.pair.order.2 _ _ (Y v).fst (Z (φ v)).fst n).trans
    (add_le_add le_rfl ((add_le_add (h.first.by_mean hι (h.main hv) (h.early_left hv))
      (h.second.by_mean hι (h.other hv) (h.early_right hv))).trans_eq ?_))
  rw [← h.equal _ hv]
  rcases le_total v (φ v) with he|he
  · rw [earlier,min_eq_left he,sub_self,abs_zero,mul_zero,zero_add,abs_sub_comm]
  · rw [earlier,min_eq_right he,h.equal _ hv,sub_self,abs_zero,mul_zero,add_zero]

end Aligned

end FoldManifolds
