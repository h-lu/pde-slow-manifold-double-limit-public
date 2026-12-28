module
public import Solution.Fold.Attraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity of the branch up to contact and openness at positive height
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def pairCL : ℝ × X →L[ℝ] D := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).symm.toContinuousLinearMap

@[simp] theorem pairCL_apply (x : ℝ × X) : pairCL x = par x.1 x.2 := rfl

variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {a b s t x x' : ℝ} {z z' : W} {n : ℕ} {v : X}

theorem continuous_af (n : ℕ) (hz : ‖z‖ < h.Z₀) : ContinuousAt (h.af n) z := by
  have hl : LipschitzOnWith ⟨_,(div_pos h.pos h.cpos).le⟩ (h.af n) {u | ‖u‖ < h.rad} :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq,dist_eq_norm]; exact h.af_lipschitz _ hx hy
  exact hl.continuousOn.continuousAt
    (continuousAt_id.norm (gt_mem_nhds (hz.trans_le h.room.2)))

theorem continuous_level (n : ℕ) (hz : ‖z‖ < h.Z₀) : ContinuousAt (h.level n) z := by
  have hl : LipschitzOnWith ⟨_,h.bendLip_pos.le⟩ (h.level n) {u | ‖u‖ < h.rad} :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq,dist_eq_norm]; exact h.level_lipschitz _ hx hy
  exact hl.continuousOn.continuousAt
    (continuousAt_id.norm (gt_mem_nhds (hz.trans_le h.room.2)))

theorem continuous_gap (n : ℕ) (hz : ‖tail v‖ < h.Z₀) : ContinuousAt (h.gap n) v :=
  (coeffCL 0).continuous.continuousAt.sub ((h.continuous_level n hz).comp tailCL.continuous.continuousAt)

theorem positive_nhds (hv : v ∈ h.strip n) (hp : 0 < h.gap n v) : h.strip n ∈ 𝓝 v := by
  have hu := (h.continuous_gap n hv.2.1).eventually (Ioo_mem_nhds hp hv.2.2.2)
  have hx : ∀ᶠ w : X in 𝓝 v, |w 0| < d.V :=
    (coeffCL 0).continuous.continuousAt.abs.eventually (gt_mem_nhds hv.1)
  have hz : ∀ᶠ w : X in 𝓝 v, ‖tail w‖ < h.Z₀ :=
    tailCL.continuous.continuousAt.norm.eventually (gt_mem_nhds hv.2.1)
  filter_upwards [hx,hz,hu] with w hw hz hu using ⟨hw,hz,hu.1.le,hu.2⟩

theorem continuous_left (n : ℕ) : ContinuousOn (h.left n) (h.strip n) := by
  have hl : LipschitzOnWith ⟨_,h.offsetCost_pos.le⟩ (fun q : D => h.offset n q.fst q.snd)
      {q | ‖q.snd‖ < h.Z₀ ∧ q.fst ∈ Ico 0 (Real.sqrt h.H)} :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq,dist_eq_norm]; exact h.offset_diff n hx.1 hy.1 hx.2 hy.2
  have hc : ContinuousOn (h.gap n) (h.strip n) := fun _ hv =>
    (h.continuous_gap n hv.2.1).continuousWithinAt
  have hm : ContinuousOn (fun v => h.af n (tail v)) (h.strip n) := fun _ hv =>
    ((h.continuous_af _ hv.2.1).comp tailCL.continuous.continuousAt).continuousWithinAt
  have hi := pairCL.continuous.comp_continuousOn (hc.sqrt.prodMk tailCL.continuous.continuousOn)
  refine (hm.sub (hl.continuousOn.comp hi (fun v hv => ⟨hv.2.1,h.sqrt_mem hv⟩))).congr ?_
  exact fun v hv => h.left_eq hv

theorem patch (hv : v ∈ h.strip n) (a : ℝ) : par a v ∈ slowPatch d.V₁ d.Z := by
  have he := slowPatch_label a (hv.1.trans d.vroom) (hv.2.1.trans_le h.zslow)
  rw [vOf_decompose] at he
  exact he

theorem continuous_field (n : ℕ) : ContinuousOn (h.field n) (h.strip n) := by
  have hi := pairCL.continuous.comp_continuousOn ((h.continuous_left n).prodMk continuousOn_id)
  have hg : ContinuousOn (d.G n) (slowPatch d.V₁ d.Z) := fun _ hx =>
    (d.graph_smooth n hx).1.continuousAt.continuousWithinAt
  exact (flatLI.continuous.comp_continuousOn (h.continuous_left n)).add
    (hg.comp hi (fun _ hv => h.patch hv _))

end BranchPlan

end FoldManifolds
