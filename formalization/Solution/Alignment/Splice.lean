module
public import Solution.Alignment.Continuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splicing interval correspondences and passing to the oriented arc distance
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
variable {P₀' W₀ W₁ : ℝ}

namespace TimeChange

theorem refl (h : a ≤ b) : TimeChange a b a b id :=
  ⟨h,continuousOn_id,strictMonoOn_id,rfl,rfl⟩

theorem line (hab : a < b) (hac : a < c) (e : ℝ) :
    ∃ φ, TimeChange a b a c φ ∧ ∀ v ∈ Icc a b, |timeSlip e φ v| ≤ |e*(c-b)| := by
  let φ := fun x => a + (x-a)/(b-a)*(c-a)
  have hb := sub_pos.mpr hab
  refine ⟨φ,⟨hab.le,by unfold φ; fun_prop,fun x _ y _ hxy =>
    add_lt_add_right (mul_lt_mul_of_pos_right
      ((div_lt_div_iff_of_pos_right hb).mpr (by linarith)) (sub_pos.mpr hac)) _,
    by simp [φ],by simp [φ,div_self hb.ne']⟩,fun v hv => ?_⟩
  have hi : timeSlip e φ v = (v-a)/(b-a)*(e*(c-b)) := by
    unfold timeSlip φ; field_simp; ring
  rw [hi,abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hv.1) hb.le)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hb).mpr (by linarith [hv.2]))

theorem zero (hb : 0 < b) (hc : 0 < c) : TimeChange 0 b 0 c (fun v => v/b*c) :=
  ⟨hb.le,by fun_prop,fun _ _ _ _ h => mul_lt_mul_of_pos_right
    ((div_lt_div_iff_of_pos_right hb).mpr h) hc,by simp,by simp [div_self hb.ne']⟩

theorem splice (h : TimeChange a b a' b' φ) (g : TimeChange b c b' c' ψ) :
    ∃ χ, TimeChange a c a' c' χ ∧ EqOn χ φ (Icc a b) ∧ EqOn χ ψ (Icc b c) := by
  let χ := fun x => if x ≤ b then φ x else ψ x
  have hl : EqOn χ φ (Icc a b) := fun x hx => ite_eq_left hx.2
  have hr : EqOn χ ψ (Icc b c) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hi
    · exact (ite_eq_left le_rfl).trans (h.right.trans g.left.symm)
    · exact ite_eq_right hi.not_ge
  refine ⟨χ,⟨h.order.trans g.order,?_,?_,(hl (left_mem_Icc.mpr h.order)).trans h.left,
    (hr (right_mem_Icc.mpr g.order)).trans g.right⟩,hl,hr⟩
  · rw [← Icc_union_Icc_eq_Icc h.order g.order]
    exact (h.cont.congr hl).union_of_isClosed (g.cont.congr hr) isClosed_Icc isClosed_Icc
  intro x hx y hy hh
  rcases le_or_gt y b with h₁ | h₁
  · have hx' := show x ∈ Icc a b from ⟨hx.1,hh.le.trans h₁⟩
    have hy' := show y ∈ Icc a b from ⟨hy.1,h₁⟩
    rw [hl hx',hl hy']
    exact h.mono hx' hy' hh
  have hy' := show y ∈ Icc b c from ⟨h₁.le,hy.2⟩
  rw [hr hy']
  rcases le_total b x with h₂ | h₂
  · have hx' := show x ∈ Icc b c from ⟨h₂,hx.2⟩
    rw [hr hx']; exact g.mono hx' hy' hh
  have hx' := show x ∈ Icc a b from ⟨hx.1,h₂⟩
  rw [hl hx']
  exact (h.maps hx').2.trans_lt (g.left.symm.trans_lt (g.mono (left_mem_Icc.mpr g.order) hy' h₁))

theorem unit {F G : Arc} (h : TimeChange 0 1 0 1 φ)
    (hh : ∀ x : unitInterval, ‖obs p s (F x)-obs p s (G (h.iso x))‖ ≤ C) :
    ordered p s F G ≤ C := ordered_le (π := h.iso.toHomeomorph) h.iso.strictMono hh

end TimeChange

def timedArc (Y : Path) (t : ℝ) : Arc := fun x => Y (x.val*t)

theorem TimeChange.ordered (h : TimeChange 0 t 0 u φ) (ht : 0 < t) (hu : 0 < u)
    (hb : ∀ v ∈ Icc 0 t, ‖obs p s (Y v)-obs p s (Z (φ v))‖ ≤ C) :
    FoldManifolds.ordered p s (timedArc Y t) (timedArc Z u) ≤ C := by
  have hi : TimeChange 0 1 0 t (fun v => v*t) := by simpa using TimeChange.zero one_pos ht
  have hj := TimeChange.zero hu one_pos
  have hc := (hi.comp h).comp hj
  refine hc.unit (fun x => ?_)
  rw [timedArc,timedArc,hc.iso_val,Function.comp_apply,Function.comp_apply,mul_one,
    div_mul_cancel₀ _ hu.ne']
  exact hb _ (hi.maps x.2)

end FoldManifolds

