module
public import Solution.Reduced.Original
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gluing the reduced and outgoing arcs at the common fold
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

theorem junction : h.left n (q.path q.T) = h.af n (tail (q.path q.T)) := by
  simp [BranchPlan.left,q.terminal]

theorem arc {red : W → ℝ → X} {T : W → ℝ} (hr : red w = q.path) (ht : T w = q.T) :
    Continuous (singularArc p (h.crit n red T) w) := by
  let a := h.af n (tail (q.path q.T))
  let f (s : unitInterval) := 2*s.val*q.T
  let g (s : unitInterval) := a + (2*s.val-1)*(p.ρ-a)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hc : Continuous (fun t => d.point n (par t (q.path q.T))) := by
    have hv := q.in_strip (right_mem_Icc.mpr q.first.1.1.le)
    have hi := d.point_cont n hv.1.le (hv.2.1.trans_le h.zslow)
    rwa [vOf_decompose] at hi
  have hm : MapsTo f {s : unitInterval | s.val ≤ 1/2} (Icc 0 q.T) := by
    intro s hs
    have hp := q.first.1.1
    change s.val ≤ 1/2 at hs
    unfold f
    exact ⟨mul_nonneg (mul_nonneg (by norm_num) s.property.1) hp.le,
      mul_le_of_le_one_left hp.le (by linarith)⟩
  unfold singularArc foldA contact
  dsimp only [BranchPlan.crit]
  rw [hr,ht]
  refine continuous_if_le continuous_subtype_val continuous_const
    (pt_continuousOn (q.field_cont.comp hf.continuousOn hm)
      (q.path_cont.comp hf).continuousOn) (hc.comp hg).continuousOn ?_
  intro s hs
  have he : f s = q.T := by unfold f; rw [hs]; ring
  have hj : g s = a := by unfold g; rw [hs]; ring
  change pt (h.field n (q.path (f s))) (q.path (f s)) = d.point n (par (g s) (q.path q.T))
  rw [he,hj,BranchPlan.field,q.junction]
  rfl

end SlowTrace

end FoldManifolds
