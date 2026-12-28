module
public import Solution.LinearFlow.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform first variation and quadratic error of the mild solution
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

variable {a R : ℝ} {V V' : Path}

def stepLength (p : Data) (e : ℝ) := last p e - past p e
def flowCost (p : Data) (l : ℕ) (b C e : ℝ) :=
  Real.exp (forceLip p l b C*stepLength p e)

theorem flowCost_pos (p : Data) (l : ℕ) (b C e : ℝ) : 0 < flowCost p l b C e :=
  Real.exp_pos _

theorem CutDomain.le_cost (h : CutDomain p l K b C) (ht : t ∈ stepInterval p e) :
    Real.exp (forceLip p l b C*(t-past p e)) ≤ flowCost p l b C e :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) h.lip_nonneg)

theorem CutDomain.depend (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hy : Extended p n e (past p e) (last p e) Y)
    (hz : Extended p n e (past p e) (last p e) Z) (ht : t ∈ stepInterval p e) :
    ‖Y t-Z t‖ ≤ flowCost p l b C e * ‖Y (past p e)-Z (past p e)‖ := by
  have hi := h.dependent he (s := p.h) ⟨by linarith [h.order],le_rfl⟩ hy hz ht
  rw [obs_self,obs_self] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (h.le_cost ht) (norm_nonneg _))

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1)
include h he

theorem stepLength_pos : 0 < stepLength p e := sub_pos.mpr (h.interval he)

theorem uniform (hv : VarPath p n e Y 0 V) (ht : t ∈ stepInterval p e) :
    ‖V t‖ ≤ flowCost p l b C e * ‖V (past p e)‖ :=
  (h.growth he hv ht).trans (mul_le_mul_of_nonneg_right (h.le_cost ht) (norm_nonneg _))

theorem residual (hv : Evolution p pde e (past p e) (last p e) V F)
    (hr : 0 ≤ R) (hF : ∀ t ∈ stepInterval p e,
       ‖F t - rhsJac p n e t (Y t) (0,V t)‖ ≤ R) (ht : t ∈ stepInterval p e) :
    ‖V t‖ ≤ flowCost p l b C e * (‖V (past p e)‖ + stepLength p e*R) := by
  have := h.stepLength_pos he
  refine (hv.stability he.1.le h.lip_nonneg hr (fun r h₁ => ?_) ht).trans
    (mul_le_mul_of_nonneg_right (h.le_cost ht) (add_nonneg (norm_nonneg _) (mul_nonneg this.le hr)))
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (hF r h₁) (h.lipschitz_field he h₁ n _ _))

include he'

theorem change_norm (ht : t ∈ stepInterval p e) (n : ℕ) (x y v : E) (a : ℝ) :
    ‖rhsJac p n e t x (a,v)-rhsJac p n e t y (a,v)‖ ≤
      2*jacLip p l b C M * ‖x-y‖ * (|a|+‖v‖) := by
  have hi := (h.shift he ht he' (i := p.h) ⟨by linarith [h.order],le_rfl⟩ n x y (a,v)).total he'
  simpa only [obs_self,orderSize,mul_assoc] using hi

theorem taylor (ht : t ∈ stepInterval p e) (n : ℕ) (x y : E) :
    ‖cutForce p n e t y-cutForce p n e t x - rhsJac p n e t x (0,y-x)‖ ≤
      2*jacLip p l b C M * ‖y-x‖^2 := by
  have := h.jacLip_nn
  refine quadratic_remainder (A := fun u => rhsJac p n e t u ∘L ContinuousLinearMap.inr ℝ ℝ E)
    (u := cutForce p n e t) convex_univ (mem_univ x) (mem_univ y) (by positivity)
    (fun z _ => ((h.rhs_smooth he ht n z).differentiableAt one_ne_zero).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right t z)) (fun z _ => ?_)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simpa only [abs_zero,zero_add] using! h.change_norm he he' ht n z x v 0

theorem remainder (hy : Extended p n e (past p e) (last p e) Y)
    (hz : Extended p n e (past p e) (last p e) Z) (hv : VarPath p n e Y 0 V)
    (ht : t ∈ stepInterval p e) :
    ‖Z t-Y t-V t‖ ≤ flowCost p l b C e *
      (‖Z (past p e)-Y (past p e)-V (past p e)‖ + stepLength p e *
        (2*jacLip p l b C M*(flowCost p l b C e*‖Z (past p e)-Y (past p e)‖)^2)) := by
  have := h.jacLip_nn
  let R := 2*jacLip p l b C M * (flowCost p l b C e*‖Z (past p e)-Y (past p e)‖)^2
  have hR : 0 ≤ R := by unfold R; positivity
  have hd := (hz.evolution.full.difference hy.evolution.full).difference
    (F := (fun t => cutForce p n e t (Z t)) - (fun t => cutForce p n e t (Y t)))
    (H := fun t => rhsJac p n e t (Y t) (0,V t)) (Z := V) hv
  refine h.residual he (Y := Y) (n := n) (V := Z-Y-V) hd hR (fun r hr => ?_) ht
  simp only [Pi.sub_apply]
  rw [sub_sub,← map_add,Prod.mk_add_mk,zero_add,add_sub_cancel]
  exact (h.taylor he he' hr n (Y r) (Z r)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h.depend he hz hy hr) _) (by positivity))

end ForceJets


end FoldManifolds
