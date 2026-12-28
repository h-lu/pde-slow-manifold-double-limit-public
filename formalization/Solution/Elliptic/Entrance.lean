module
public import Solution.Elliptic.Comparison
public import Solution.Selection.Seeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single entrance neighborhood for all elliptic branches and all trial equilibria
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

def baseField (p : Data) (k : Critical) (w : W) := U k (atBase p w)
def basePair (p : Data) (k : Critical) (w : W) := pt (baseField p k w) (atBase p w)

@[simp] theorem atBase_zero (p : Data) : atBase p 0 = flat p.b := by
  simp [atBase,vOf]

theorem atBase_sub (p : Data) (w w' : W) : atBase p w - atBase p w' = ext (w-w') := by
  rw [atBase,atBase,vOf,vOf,add_sub_add_left_eq_sub]
  exact (extLI.map_sub w w').symm

theorem cont_atBase (p : Data) : Continuous (atBase p) :=
  continuous_const.add extLI.continuous

theorem ballN.shrink {t : ℝ} (hw : w ∈ ballN n r) (ht : t ∈ Icc 0 1) :
    t • w ∈ ballN n r ∧ ‖t • w‖ ≤ ‖w‖ := by
  have he : ‖t • w‖ ≤ ‖w‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact ⟨⟨((clipCL n).map_smul t w).trans (congrArg (t • ·) hw.1),he.trans_lt hw.2⟩,he⟩

theorem EntranceData.zero (h : EntranceData p n k) : baseField p k 0 = flat (ub p) := by
  rw [baseField,atBase_zero,h.base]

namespace RootPatch
variable (h : RootPatch p r)
include h

theorem resize (a : ℝ) : RootPatch {p with r := a} r :=
  ⟨h.order,h.length,h.sections,h.pos,h.regular,h.smooth,h.bound⟩

theorem restrict (hδ : δ ∈ Ioc 0 r) : RootPatch p δ :=
  ⟨h.order,h.length,h.sections,hδ.1,fun x hx => h.regular x (ball_subset_ball hδ.2 hx),
    fun x hx => h.smooth x (ball_subset_ball hδ.2 hx),fun x hx y hy =>
      h.bound x (ball_subset_ball hδ.2 hx) y (ball_subset_ball hδ.2 hy)⟩

theorem entrance (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r))
    (ht : (rootLip p + 1) * ‖w‖ < r / 2) :
    basePair p k w ∈ ball (rootState p) r := by
  have hp := h.pos
  have hl := h.lip
  have hn : ‖w‖ < r / 2 := by nlinarith [norm_nonneg w]
  let f := fun t : ℝ => baseField p k (t • w)
  have hc : ContinuousOn f (Icc 0 1) := by
    intro t h₀
    have ha : Continuous (fun a : ℝ => atBase p (a • w)) :=
      (cont_atBase p).comp (continuous_id.smul continuous_const)
    exact ((hg.smooth _ (ballN.shrink hw h₀).1).continuousAt.comp
      (f := fun a : ℝ => atBase p (a • w)) ha.continuousAt).continuousWithinAt
  have h₁ : ‖baseField p k w - flat (ub p)‖ < r/2 := by
    by_contra! he
    have hf : r/2 ∈ Icc ‖f 0 - flat (ub p)‖ ‖f 1 - flat (ub p)‖ := by
      simp only [f,zero_smul,one_smul,hg.zero,sub_self,norm_zero]
      exact ⟨by positivity,he⟩
    obtain ⟨t,ht',he'⟩ := intermediate_value_Icc zero_le_one
      ((hc.sub (continuousOn_const (c := flat (ub p)))).norm) hf
    obtain ⟨hw',hs⟩ := ballN.shrink hw ht'
    have hv : ‖atBase p (t • w) - flat p.b‖ = ‖t • w‖ := by
      rw [atBase,vOf,add_sub_cancel_left,norm_ext]
    have hy : pt (f t) (atBase p (t • w)) ∈ ball (rootState p) r := by
      rw [mem_ball,dist_eq_norm,rootState,pt_sub]
      refine (norm_pt_le _ _).trans_lt ?_
      change ‖f t - flat (ub p)‖ = r/2 at he'
      rw [hv,he']; linarith
    have hi := h.strong (hg.elliptic _ hw') (h.base n) hy (mem_ball_self hp)
    rw [hv] at hi
    change ‖f t - flat (ub p)‖ = r/2 at he'
    change ‖f t - flat (ub p)‖ ≤ _ at hi
    linarith [mul_le_mul_of_nonneg_left hs (one_pos.trans_le hl).le,norm_nonneg w]
  rw [mem_ball,dist_eq_norm,rootState,basePair,pt_sub]
  refine (norm_pt_le _ _).trans_lt ?_
  rw [atBase,vOf,add_sub_cancel_left,norm_ext]
  linarith

theorem small (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r))
    (ht : (rootLip p + 1) * ‖w‖ < r / 2) :
    ‖baseField p k w - flat (ub p)‖ ≤ rootLip p * ‖w‖ := by
  have hi := h.strong (hg.elliptic _ hw) (h.base n) (h.entrance hg hw ht) (mem_ball_self h.pos)
  rw [show atBase p w - flat p.b = ext w from add_sub_cancel_left _ _,norm_ext] at hi
  exact hi

theorem trial (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r))
    (ht : (rootLip p + 1) * ‖w‖ < r / 2)
    (he : Elliptic p n u (atBase p w)) (hu : ‖u - flat (ub p)‖ < r/2) :
    u = baseField p k w := by
  refine h.unique he (hg.elliptic _ hw) ?_ (h.entrance hg hw ht)
  rw [mem_ball,dist_eq_norm,rootState,pt_sub]
  refine (norm_pt_le _ _).trans_lt ?_
  rw [atBase,vOf,add_sub_cancel_left,norm_ext]
  nlinarith [norm_nonneg w,h.lip]

end RootPatch

end FoldManifolds
