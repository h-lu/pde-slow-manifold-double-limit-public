module
public import Solution.Reduced.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One family of singular orbits on the entire entrance ball
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {δ : ℝ}

theorem path_selection (hδ : 0 < δ) :
    ∃ r > 0, ∀ n, ∃ (red : W → ℝ → X) (T : W → ℝ), ∀ w ∈ ballN n r,
      ∃ q : SlowTrace h δ n w, red w = q.path ∧ T w = q.T := by
  obtain ⟨r,hr,hh⟩ := h.traces hδ
  refine ⟨r,hr,fun n => ?_⟩
  let v := fun w (hw : w ∈ ballN n r) => Classical.choice (hh n w hw)
  refine ⟨fun w => if hw : w ∈ ballN n r then (v w hw).path else 0,
    fun w => if hw : w ∈ ballN n r then (v w hw).T else 0,
    fun w hw => ⟨v w hw,by simp only [dite_eq_left hw],by simp only [dite_eq_left hw]⟩⟩

theorem singular_family :
    ∃ c ∈ Ioc 0 h.floor, ∃ C ≥ h.ceiling, ∃ r₀ > 0, ∃ k : ℕ → Critical,
      ∀ r ∈ Ioc 0 r₀, ∀ n, SectionSingular {p with r := r} d.Y n (h.box c C) (k n) := by
  obtain ⟨c,hc,C,hC,δ,hδ,ho⟩ := h.outgoing
  obtain ⟨R,hR,hh⟩ := h.path_selection hδ.1
  choose red T he using hh
  refine ⟨c,hc,C,hC,min R (h.Z₀/4),lt_min hR (by linarith [h.room.1]),
    fun n => h.crit n (red n) (T n),fun r hr n => ?_⟩
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr.2
  refine ⟨h.graph hc hC (show 2*r < h.Z₀ by linarith [h.room.1]) n _ _,fun w hw => ?_⟩
  obtain ⟨q,hv,ht⟩ := he n w ⟨hw.1,hw.2.trans_le hr₁⟩
  have hq := q.within (right_mem_Icc.mpr q.first.1.1.le)
  have hb := ho n (red n) (T n) w
  have hj : contact (h.crit n (red n) (T n)) w = q.path q.T := by
    change red n w (T n w) = _
    rw [ht,hv]
  dsimp only at hb
  rw [hj] at hb
  exact ⟨q.reduced hv ht c C,hb (q.active hq) (q.tail_bound hq).1 q.terminal,q.arc hv ht⟩

theorem frozen_family (ha : h.A ≤ d.Y) :
    ∃ q, ∃ r₀ > 0, ∃ k : ℕ → Critical, ∀ r ∈ Ioc 0 r₀, ∀ n, Singular {p with r := r} n q (k n) := by
  obtain ⟨c,_,C,_,r₀,hr,k,hk⟩ := h.singular_family
  exact ⟨h.box c C,r₀,hr,k,fun r h' n =>
    ⟨(hk r h' n).1.frozen ha,(hk r h' n).2⟩⟩

end BranchPlan

theorem Sections.singular (hs : Sections p) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hK : AlgebraBound p K) (hR : Admissible p.R) :
    ∃ q, ∃ Y > 0, FieldMargins p K Y q ∧
      ∃ r₀ > 0, ∃ k : ℕ → Critical, ∀ r ∈ Ioc 0 r₀, ∀ n,
        SectionSingular {p with r := r} Y n q (k n) := by
  obtain ⟨d,⟨h⟩⟩ := hs.branch hh hL hK hR
  obtain ⟨c,_,C,_,hr⟩ := h.singular_family
  exact ⟨_,d.Y,d.ypos,h.margins c C,hr⟩


end FoldManifolds
