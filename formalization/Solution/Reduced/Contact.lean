module
public import Solution.Reduced.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First contact from strictly positive heights
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
  {h : BranchPlan d} {n : ℕ} {w : W} {t δ : ℝ}

namespace SlowTrace
variable (q : SlowTrace h δ n w)

def T := hitTime (fun t => -h.gap n (q.path t)) 0

theorem gap_cont : ContinuousOn (fun t => h.gap n (q.path t)) (Icc 0 (2*p.b)) :=
  fun _ ht => ((h.continuous_gap n (q.tail_bound ht).2).comp q.path_cont.continuousAt).continuousWithinAt

theorem first : q.T ∈ Ioc 0 (2*p.b) ∧ First (fun t => -h.gap n (q.path t)) 0 q.T 0 := by
  have hb := d.tests.sections.1
  have hp : 0 ≤ 2*p.b := by positivity
  apply first_hitTime q.gap_cont.neg _ _ hp
  · have he := (abs_lt.mp (q.near (left_mem_Icc.mpr hp))).1
    simp only [Pi.neg_apply]; linarith
  · have he := (abs_lt.mp (q.near (right_mem_Icc.mpr hp))).2
    simp only [Pi.neg_apply]; linarith

theorem terminal : h.gap n (q.path q.T) = 0 := neg_eq_zero.mp q.first.2.2.1
theorem time_bounds : p.b/2 < q.T ∧ q.T < 2*p.b := by
  have h₀ := q.near (Ioc_subset_Icc_self q.first.1)
  rw [q.terminal] at h₀
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h₀
  constructor <;> linarith [d.tests.sections.1]

theorem before (ht : t ∈ Ico 0 q.T) : 0 < h.gap n (q.path t) :=
  neg_neg_iff_pos.mp (q.first.2.2.2 _ ht)

theorem holds (ht : t ∈ Icc 0 q.T) : 0 ≤ h.gap n (q.path t) := by
  rcases ht.2.eq_or_lt with rfl|hh
  · exact q.terminal.ge
  · exact (q.before ⟨ht.1,hh⟩).le

theorem within (ht : t ∈ Icc 0 q.T) : t ∈ Icc 0 (2*p.b) := Icc_subset_Icc_right q.first.1.2 ht

theorem mean_bounds (ht : t ∈ Icc 0 q.T) : p.b-t ∈ Icc (-p.b) p.b :=
  ⟨by linarith [(q.within ht).2],sub_le_self _ ht.1⟩

theorem in_strip (ht : t ∈ Icc 0 q.T) : q.path t ∈ h.strip n := by
  have hz := (q.tail_bound (q.within ht)).2
  have hb : |q.path t 0| < d.V := by
    rw [q.coordinate (q.within ht)]
    exact (abs_le.mpr (q.mean_bounds ht)).trans_lt d.vertical
  refine ⟨hb,hz,q.holds ht,?_⟩
  rw [BranchPlan.gap,q.coordinate (q.within ht)]
  exact (sub_le_sub_right (q.mean_bounds ht).2 _).trans_lt (h.entrance n _ hz).2

theorem field_cont : ContinuousOn (h.field n ∘ q.path) (Icc 0 q.T) :=
  (h.continuous_field n).comp q.path_cont.continuousOn fun _ ht => q.in_strip ht

end SlowTrace

end FoldManifolds
