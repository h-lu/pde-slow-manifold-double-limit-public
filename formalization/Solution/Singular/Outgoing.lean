module
public import Solution.Singular.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The entire outgoing frozen segment has the contact clock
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

def outMean (p : Data) (a s : ℝ) := a+(2*s-1)*(p.ρ-a)

theorem outMean_change (ha : a < p.ρ) :
    TimeChange (1/2) 1 a p.ρ (outMean p a) :=
  ⟨by norm_num,by unfold outMean; fun_prop,
    fun _ _ _ _ h => add_lt_add_right (mul_lt_mul_of_pos_right (by linarith)
      (sub_pos.mpr ha)) _,by unfold outMean; ring,by unfold outMean; ring⟩

namespace ReducedProfile
variable (m₀ : ReducedProfile q n w₀ T Z)
include m₀

theorem out_state (hv : aMean (Z T) ≤ v) :
    let w := q.block.point n (par v (Z T).snd)
    aMean w = v ∧ SingularState q n Z T w := by
  let w := q.block.point n (par v (Z T).snd)
  have ht := right_mem_Icc.mpr m₀.positive.le
  have hi : par v (Z T).snd ∈ slowPatch q.block.V₁ q.block.Z := by
    have hh := m₀.label_mem ht
    rw [footCL_apply] at hh
    exact hh
  have ha : aMean w = v := by
    unfold w
    rw [aMean,FrozenPlan.point,pt_fst,par_fst,lp.coeFn_add,Pi.add_apply,
      q.block.graph_mean n hi,flat_apply,ite_eq_left rfl,add_zero]
  have he : w.snd = (Z T).snd := rfl
  refine ⟨ha,he,?_,?_⟩
  · change q.block.foot n w = w
    rw [FrozenPlan.foot,footCL_apply,ha,he]
  · change q.branch.clipped n (aMean w) (labelPath Z T) = _
    have hc := m₀.exact_clock ht
    rw [m₀.end_mean] at hv hc
    rw [ha,BranchPlan.clipped,min_eq_right hv,← hc,BranchPlan.clipped,min_self]

theorem out_equal : q.block.point n (par (aMean (Z T)) (Z T).snd) = Z T := by
  rw [← footCL_apply]
  exact m₀.attached (right_mem_Icc.mpr m₀.positive.le)

theorem fold : foldA (q.κ n) w₀ = aMean (Z T) := by
  rw [m₀.end_mean,m₀.path,m₀.time,foldA,contact,labelPath,incoming,pt_snd,q.series.crit n]
  rfl

theorem in_arc {x : unitInterval} (hx : x.val ≤ 1/2) :
    singularArc p (q.κ n) w₀ x = Z (2*x.val*T) := by
  rw [m₀.path,m₀.time,singularArc,ite_eq_left hx]
  rfl

theorem out_arc {x : unitInterval} (hx : 1/2 ≤ x.val) :
    singularArc p (q.κ n) w₀ x =
      q.block.point n (par (outMean p (aMean (Z T)) x.val) (Z T).snd) := by
  rcases hx.eq_or_lt with he|he
  · rw [m₀.in_arc he.ge,← he,show 2*(1/2)*T = T by ring,
      show outMean p (aMean (Z T)) (1/2) = aMean (Z T) by unfold outMean; ring,m₀.out_equal]
  have hv : contact (q.κ n) w₀ = (Z T).snd := by rw [m₀.path,m₀.time]; rfl
  rw [singularArc,ite_eq_right he.not_ge]
  dsimp only
  rw [m₀.fold,hv,q.series.crit n]
  rfl

end ReducedProfile

end FoldManifolds
