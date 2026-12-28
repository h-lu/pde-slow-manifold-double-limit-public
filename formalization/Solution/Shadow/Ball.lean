module
public import Solution.Shadow.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quantitative fixed point on a closed ball
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem contraction_ball {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
    {r q d : ℝ} {f : Y → Y} (hr : 0 ≤ r) (hq : q ∈ Ico 0 1)
    (hd : ‖f 0‖ ≤ d) (hs : d ≤ (1-q)*r)
    (hf : ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r → ‖f x-f y‖ ≤ q*‖x-y‖) :
    ∃ x, f x = x ∧ ‖x‖ ≤ r ∧ ‖x‖ ≤ d/(1-q) := by
  let U := closedBall (0:Y) r
  have h₀ : (0:Y) ∈ U := mem_closedBall_self hr
  have he x (hx : ‖x‖ ≤ r) : ‖f x‖ ≤ q*‖x‖+d := by
    have h := hf x hx 0 (by simpa)
    rw [sub_zero] at h
    exact (norm_le_norm_sub_add _ (f 0)).trans (add_le_add h hd)
  have him : MapsTo f U U := by
    intro x hx
    have h := mem_closedBall_zero_iff.mp hx
    exact mem_closedBall_zero_iff.mpr ((he x h).trans
      (by linarith [mul_le_mul_of_nonneg_left h hq.1]))
  let : CompleteSpace U := (isClosed_closedBall (x := (0:Y)) (ε := r)).completeSpace_coe
  let : Nonempty U := ⟨⟨0,h₀⟩⟩
  let F : U → U := fun x => ⟨f x,him x.property⟩
  have hc : ContractingWith ⟨q,hq.1⟩ F := by
    refine ⟨hq.2,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    exact hf x (mem_closedBall_zero_iff.mp x.property) y (mem_closedBall_zero_iff.mp y.property)
  let x := hc.fixedPoint F
  have hfix : f x = x := congrArg (fun z : U => (z:Y)) hc.fixedPoint_isFixedPt
  have hx := mem_closedBall_zero_iff.mp x.property
  have hh := he _ hx
  rw [hfix] at hh
  exact ⟨x,hfix,hx,(le_div_iff₀ (sub_pos.mpr hq.2)).mpr (by linarith)⟩

end FoldManifolds

