module
public import Solution.Singular.Incoming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometry of the reduced solution and its launch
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
variable {f₀ f₁ : ℝ → X}
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}
variable {w₀ w₁ : W} {k₀ : Critical} {δ₀ : ℝ}

namespace ReducedProfile
variable (m₀ : ReducedProfile q n w₀ T Z)
include m₀

theorem times : T ∈ Ioo (p.b/2) (2*p.b) := by
  rw [m₀.time]
  exact ⟨m₀.reduced.1,m₀.reduced.2.1⟩

theorem positive : 0 < T := (half_pos q.domain.entry).trans m₀.times.1

theorem start : (Z 0).snd = atBase p w₀ := by
  rw [m₀.path]
  exact m₀.reduced.2.2.1

theorem field (s : ℝ) : Z s = pt (q.branch.field n (Z s).snd) (Z s).snd := by
  rw [← m₀.formula]; rfl

theorem center (hs : s ∈ Icc 0 T) : |bMean (Z s)| ≤ p.b := by
  rw [m₀.clock _ hs]
  exact abs_le.mpr ⟨by linarith [hs.2,m₀.times.2],sub_le_self _ hs.1⟩

theorem label_mem (hs : s ∈ Icc 0 T) :
    footCL (Z s) ∈ slowPatch q.block.V₁ q.block.Z := by
  refine q.block.foot_label (m₀.center hs) ?_
  rw [← ext_tail,norm_ext]
  exact (m₀.on_branch _ hs).2.1.trans_le q.branch.zslow

theorem mean (hs : s ∈ Icc 0 T) : aMean (Z s) = q.branch.left n (Z s).snd := by
  have hi := m₀.on_branch _ hs
  have hf : par (q.branch.left n (Z s).snd) (Z s).snd ∈ slowPatch q.block.V₁ q.block.Z :=
    ⟨hi.1.trans q.block.vroom,by rw [par_snd,← ext_tail,norm_ext]; exact hi.2.1.trans_le q.branch.zslow⟩
  rw [aMean,m₀.formula,BranchPlan.field,lp.coeFn_add,Pi.add_apply,
    q.block.graph_mean n hf,flat_apply,ite_eq_left rfl,add_zero]

theorem attached (hs : s ∈ Icc 0 T) : q.block.foot n (Z s) = Z s := by
  rw [FrozenPlan.foot,footCL_apply,m₀.mean hs]
  exact (m₀.field s).symm

theorem elliptic (hs : s ∈ Icc 0 T) : Elliptic p n (Z s).fst (Z s).snd := by
  rw [m₀.formula]
  exact q.branch.stationary (m₀.fixed _ hs) (m₀.on_branch _ hs)

theorem inside (hs : s ∈ Icc 0 T) : |aMean (Z s)| < q.block.A := by
  rw [m₀.mean hs]
  exact (q.branch.left_inside (m₀.on_branch _ hs)).trans_le q.branch.withinA

theorem wave (hs : s ∈ Icc 0 T) :
    waveSize (Z s) ≤ (q.block.C+1)*‖labelPath Z s‖ := by
  have hi := q.block.foot_wave n (m₀.label_mem hs)
  rw [m₀.attached hs] at hi
  rw [labelPath_norm]
  exact hi

theorem below (hs : s ∈ Icc 0 T) : aMean (Z s) ≤ q.branch.af n (labelPath Z s) := by
  rw [m₀.mean hs]
  exact q.branch.left_le_fold (m₀.on_branch _ hs)

theorem exact_clock (hs : s ∈ Icc 0 T) :
    q.branch.clipped n (aMean (Z s)) (labelPath Z s) = p.b-s := by
  rw [m₀.mean hs,labelPath,q.branch.clipped_left (m₀.on_branch _ hs)]
  exact m₀.clock _ hs

theorem end_mean : aMean (Z T) = q.branch.af n (labelPath Z T) := by
  rw [m₀.mean (right_mem_Icc.mpr m₀.positive.le),BranchPlan.left,m₀.end_point,Real.sqrt_zero,
    zero_mul,sub_zero]
  rfl

theorem end_below : aMean (Z T) < p.ρ := by
  rw [m₀.end_mean]
  exact q.branch.fold_lt n (m₀.on_branch _ (right_mem_Icc.mpr m₀.positive.le)).2.1

theorem root_distance (hs : s ∈ Icc 0 T) :
    ‖Z s-rootState p‖ ≤ (q.branch.launchSlope+q.block.C+1)*(s+‖labelPath Z s‖) := by
  have hv : ‖(Z s).snd-flat p.b‖ ≤ s+‖labelPath Z s‖ := by
    have he : (Z s).snd = flat (p.b-s)+ext (labelPath Z s) := by
      rw [← m₀.clock _ hs]; exact (vOf_decompose _).symm
    calc
      _ = ‖(flat (p.b-s)-flat p.b)+ext (labelPath Z s)‖ := by
        conv => lhs; rw [he,add_sub_right_comm]
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        rw [← show flat (p.b-s-p.b) = flat (p.b-s)-flat p.b from flatLI.map_sub _ _,
          norm_flat,norm_ext,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hs.1]
  have hx := (q.branch.launch_field (m₀.on_branch _ hs)).trans (mul_le_mul_of_nonneg_left hv
    (add_nonneg q.branch.launchSlope_pos.le q.graph_nn))
  refine (pair_norm_le _).trans ?_
  rw [fast_sub,slow_sub,m₀.formula,rootState,pt_fst,pt_snd,add_mul,one_mul]
  exact add_le_add hx hv

end ReducedProfile

end FoldManifolds
