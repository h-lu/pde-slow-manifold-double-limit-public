module
public import Solution.Reduced.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removal of the continuation and the exact slow-time heat identities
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

def H (t : ℝ) := flat (-1) + h.load n (t,q.y t)

theorem H_cont : Continuous q.H := by
  obtain ⟨_,_,hh⟩ := h.load_control
  exact continuous_const.add ((hh n).1.cont.comp (continuous_id'.prodMk q.cont))

theorem no_clamp (ht : t ∈ Icc 0 q.T) :
    h.flucInput (q.y t) = tail (q.path t) ∧ BranchPlan.meanTime p t = p.b-t := by
  have hi := q.within ht
  exact ⟨by rw [BranchPlan.flucInput,ballClamp_of_mem (half_pos h.room.1)
    ((q.small _ hi).trans_le (min_le_right _ _)).le,q.tail_eq hi],
    truncateAt_eq (q.mean_bounds ht)⟩

theorem argument_eq (ht : t ∈ Icc 0 q.T) :
    h.argument n (t,q.y t) = (par (h.left n (q.path t)) (tail (q.path t)),q.path t 0) := by
  obtain ⟨hz,hb⟩ := q.no_clamp ht
  have he := q.holds ht
  rw [BranchPlan.gap] at he
  dsimp only [BranchPlan.argument]
  rw [hz,hb,← q.coordinate (q.within ht),BranchPlan.raised,max_eq_left (sub_nonneg.mp he),
    vOf_decompose]

theorem H_modes (ht : t ∈ Icc 0 q.T) (j : ℕ) :
    q.H t j = slow p n 0 (pt (h.field n (q.path t)) (q.path t)) j := by
  have hv := q.in_strip ht
  have hm := d.slow_modes n ((h.left_inside hv).trans_le h.withinA).le hv.1.le
    (hv.2.1.trans_le h.zslow) j
  rw [vOf_decompose] at hm
  rw [H,BranchPlan.load,Function.comp_apply,q.argument_eq ht]
  exact hm

theorem heat_identity (j : ℕ) :
    Heat (μ p j) 0 q.T (fun t => q.path t j) (fun t => q.H t j) := by
  intro t ht
  have hi := q.heat.heat j t (q.within ht)
  dsimp only at hi ⊢
  simp only [path,H,lp.coeFn_add,Pi.add_apply,flat_apply]
  by_cases hj : j = 0
  · subst j
    have hz : EqOn (fun r => Real.exp (-μ p 0*(t-r))*(-1+h.load n (r,q.y r) 0))
        (fun _ => (-1:ℝ)) (uIcc 0 t) := by
      intro r _
      simp [BranchPlan.load,d.feedback_zero]
    simp only [ite_true]
    rw [intervalIntegral.integral_congr hz,intervalIntegral.integral_const,
      q.mean _ (q.within ht),q.mean _ (q.within ⟨le_rfl,q.first.1.1.le⟩)]
    simp [smul_eq_mul]
    ring
  · simpa only [hj,ite_false,zero_add] using hi

theorem reduced {red : W → ℝ → X} {T : W → ℝ} (hr : red w = q.path) (ht : T w = q.T)
    (c C : ℝ) : Reduced p n (h.box c C) (h.crit n red T) w := by
  have hu := q.within (right_mem_Icc.mpr q.first.1.1.le)
  change p.b/2 < T w ∧ T w < 2*p.b ∧ red w 0 = atBase p w ∧ ContinuousOn (red w) (Icc 0 (T w)) ∧
    ContinuousOn (h.field n ∘ red w) (Icc 0 (T w)) ∧ h.gap n (red w (T w)) = 0 ∧
    |h.af n (tail (red w (T w)))| < p.ρ/4 ∧ (∀ t ∈ Ico 0 (T w), 0 < h.gap n (red w t)) ∧
    ∃ H : ℝ → X, ContinuousOn H (Icc 0 (T w)) ∧
      (∀ t ∈ Icc 0 (T w), red w t ∈ h.strip n ∧ P n (red w t) = red w t ∧ red w t 0 = p.b-t ∧
        ∀ j, H t j = slow p n 0 (pt (h.field n (red w t)) (red w t)) j) ∧
      ∀ j, Heat (μ p j) 0 (T w) (fun t => red w t j) (fun t => H t j)
  rw [ht,hr]
  exact ⟨q.time_bounds.1,q.time_bounds.2,q.path_zero,q.path_cont.continuousOn,q.field_cont,
    q.terminal,h.exit n _ (q.tail_bound hu).2,fun _ ht => q.before ht,q.H,q.H_cont.continuousOn,
    fun _ ht => ⟨q.in_strip ht,q.active (q.within ht),q.coordinate (q.within ht),q.H_modes ht⟩,
    q.heat_identity⟩

end SlowTrace

end FoldManifolds
