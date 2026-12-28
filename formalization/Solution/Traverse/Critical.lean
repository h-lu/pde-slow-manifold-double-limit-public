module
public import Solution.Traverse.Uniform
public import Solution.Reduced.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The same critical graphs for both definitions of local exhaustiveness
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K B r R c C δ t : ℝ} {d : FrozenPlan p K}
  {h : BranchPlan d} {κ : ℕ → Critical} {S : Family} {n : ℕ} {w : W}

structure CriticalSeries (h : BranchPlan d) (R c C δ : ℝ) (κ : ℕ → Critical) : Prop where
  radius : 0 < R
  pos : 0 < δ
  crit : ∀ n, κ n = h.crit n (κ n).red (κ n).T
  path : ∀ n, ∀ w ∈ ballN n R, ∃ q : SlowTrace h δ n w,
    (κ n).red w = q.path ∧ (κ n).T w = q.T
  singular : ∀ r ∈ Ioc 0 R, ∀ n, SectionSingular {p with r := r} d.Y n (h.box c C) (κ n)

theorem BranchPlan.critical_series (f : BranchPlan d) :
    ∃ R c C δ κ, CriticalSeries f R c C δ κ := by
  obtain ⟨c,hc,C,hC,δ,hδ,ho⟩ := f.outgoing
  obtain ⟨R,hR,hh⟩ := f.path_selection hδ.1
  choose red T he using hh
  refine ⟨min R (f.Z₀/4),c,C,δ,fun n => f.crit n (red n) (T n),
    lt_min hR (by linarith [f.room.1]),hδ.1,fun _ => rfl,
    fun n w hw => he n w ⟨hw.1,hw.2.trans_le (min_le_left _ _)⟩,fun r hr n => ?_⟩
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr.2
  refine ⟨f.graph hc hC (show 2*r < f.Z₀ by linarith [f.room.1]) n _ _,fun w hw => ?_⟩
  obtain ⟨q,hv,ht⟩ := he n w ⟨hw.1,hw.2.trans_le hr₁⟩
  have hq := q.within (right_mem_Icc.mpr q.first.1.1.le)
  have hb := ho n (red n) (T n) w
  have hj : contact (f.crit n (red n) (T n)) w = q.path q.T := by
    change red n w (T n w) = _
    rw [ht,hv]
  dsimp only at hb
  rw [hj] at hb
  exact ⟨q.reduced hv ht c C,hb (q.active hq) (q.tail_bound hq).1 q.terminal,q.arc hv ht⟩

namespace CriticalSeries
variable (q : CriticalSeries h R c C δ κ)
include q

theorem at_sections (B : ℝ) (hr : r ∈ Ioc 0 R) (hS : S.crit = κ)
    (hE : S.ε₀ ∈ Ioo 0 (1/16)) : SectionCore {p with B := B, r := r} K S := by
  obtain ⟨_,_,_,hu,h₁,h₂,_⟩ := d.tests.sections
  refine ⟨scale_of_order_length _ d.order d.length,hE,hu,h₁,h₂,
    h.box c C,d.Y,d.ypos,h.margins c C,?_⟩
  rw [hS]
  exact q.singular r hr

theorem input (B : ℝ) : CriticalInput {p with B := B} K κ := by
  unfold CriticalInput
  filter_upwards [Ioc_mem_nhdsGT q.radius] with r hr S hS hE
  exact q.at_sections B hr hS hE

theorem local_core (ha : h.A ≤ d.Y) (B : ℝ) (hr : r ∈ Ioc 0 R) (hS : S.crit = κ)
    (hE : S.ε₀ ∈ Ioo 0 (1/16)) : Core {p with B := B, r := r} S := by
  obtain ⟨_,_,_,hu,h₁,h₂,_⟩ := d.tests.sections
  refine ⟨scale_of_order_length _ d.order d.length,hE,hu,h₁,h₂,h.box c C,?_⟩
  rw [hS]
  exact fun n => ⟨(q.singular r hr n).1.frozen ha,(q.singular r hr n).2⟩

end CriticalSeries

end FoldManifolds

