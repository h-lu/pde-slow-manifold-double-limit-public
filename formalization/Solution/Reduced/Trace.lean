module
public import Solution.Reduced.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common small entrance ball and the slow path before restriction to the first contact
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
  {h : BranchPlan d} {n : ℕ} {w : W} {t δ : ℝ}

structure SlowTrace (h : BranchPlan d) (δ : ℝ) (n : ℕ) (w : W) where
  y : ℝ → X
  M : ℝ
  cont : Continuous y
  heat : HeatPath p (ext w) M (2*p.b) y (fun t => h.load n (t,y t))
  retained : ∀ t ∈ Icc 0 (2*p.b), P n (y t) = y t
  mean : ∀ t ∈ Icc 0 (2*p.b), y t 0 = 0
  small : ∀ t ∈ Icc 0 (2*p.b), ‖y t‖ < min δ (h.Z₀/2)
  level : ∀ t ∈ Icc 0 (2*p.b), |h.level n (tail (y t))| < p.b/2

theorem BranchPlan.traces (h : BranchPlan d) (hδ : 0 < δ) :
    ∃ r > 0, ∀ n, ∀ w ∈ ballN n r, Nonempty (SlowTrace h δ n w) := by
  have hb := d.tests.sections.1
  let D := min (min δ (h.Z₀/2)) ((p.b/2) / h.bendLip)
  have hp : 0 < D := lt_min (lt_min hδ (half_pos h.room.1)) (div_pos (half_pos hb) h.bendLip_pos)
  obtain ⟨r,hr,hh⟩ := h.small_slow hp
  refine ⟨r,hr,fun n w hw => ?_⟩
  obtain ⟨M,y,hy,he,h₁⟩ := hh n w hw
  have hs (t) (ht : t ∈ Icc 0 (2*p.b)) := ((h₁ t ht).2.2).trans_le (min_le_left _ _)
  refine ⟨y,M,hy,he,fun t ht => (h₁ t ht).1,fun t ht => (h₁ t ht).2.1,hs,fun t ht => ?_⟩
  have hz : ‖tail (y t)‖ < h.rad := (norm_tail_le _).trans_lt
    (((hs t ht).trans_le (min_le_right _ _)).trans ((half_lt_self h.room.1).trans_le h.room.2))
  have hl := h.level_lipschitz n hz (show ‖(0:W)‖ < h.rad by simpa using h.rpos)
  rw [FoldPlan.level_zero,sub_zero,sub_zero] at hl
  refine hl.trans_lt ?_
  rw [mul_comm]
  exact (lt_div_iff₀ h.bendLip_pos).mp ((norm_tail_le _).trans_lt
    ((h₁ t ht).2.2.trans_le (min_le_right _ _)))

namespace SlowTrace
variable (q : SlowTrace h δ n w)

def path (t : ℝ) := flat (p.b-t) + q.y t

theorem path_cont : Continuous q.path :=
  (flatLI.continuous.comp (continuous_const.sub continuous_id')).add q.cont

theorem path_zero : q.path 0 = atBase p w := by rw [path,sub_zero,q.heat.start]; rfl

theorem point (ht : t ∈ Icc 0 (2*p.b)) : q.path t = vOf (p.b-t) (tail (q.y t)) := by
  rw [path,vOf,ext_tail,Q,P_one,q.mean _ ht,flat_zero,sub_zero]

theorem coordinate (ht : t ∈ Icc 0 (2*p.b)) : q.path t 0 = p.b-t := by
  rw [q.point ht,vOf_zero_apply]

theorem tail_eq (ht : t ∈ Icc 0 (2*p.b)) : tail (q.path t) = tail (q.y t) := by
  rw [q.point ht,tail_vOf]

theorem tail_bound (ht : t ∈ Icc 0 (2*p.b)) :
    ‖tail (q.path t)‖ < δ ∧ ‖tail (q.path t)‖ < h.Z₀ := by
  rw [q.tail_eq ht]
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ((norm_tail_le _).trans_lt (q.small _ ht))
  exact ⟨h₁,h₂.trans (half_lt_self h.room.1)⟩

theorem active (ht : t ∈ Icc 0 (2*p.b)) : P n (q.path t) = q.path t := by
  rw [path,P_add,P_flat,q.retained _ ht]

theorem near (ht : t ∈ Icc 0 (2*p.b)) : |h.gap n (q.path t) - (p.b-t)| < p.b/2 := by
  rw [BranchPlan.gap,q.coordinate ht,q.tail_eq ht,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact q.level _ ht

end SlowTrace


end FoldManifolds
