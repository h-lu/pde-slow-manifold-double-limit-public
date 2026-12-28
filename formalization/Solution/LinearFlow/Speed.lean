module
public import Solution.LinearFlow.Late
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Early and late a priori bounds for the time column
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

variable {V : Path} {a : ℝ}

def timeLip (p : Data) (l : ℕ) (b C : ℝ) := 2*fullLip p l b C

theorem timeLip_nn (p : Data) (l : ℕ) (b C : ℝ) : 0 ≤ timeLip p l b C :=
  mul_nonneg zero_le_two (mul_nonneg (compositionLip_nonneg _ _ _ _)
    (add_nonneg zero_le_one (cutConstant_nonneg _)))

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1)
include h he he'

theorem time_jac (ht : t ∈ stepInterval p e) (n : ℕ) (x y : E) :
    ‖rhsJac p n e t x (1,y)‖ ≤ timeLip p l b C + forceLip p l b C * ‖y‖ := by
  have hi := (h.full he ht he' (i := p.h) ⟨by linarith [h.order],le_rfl⟩ n x (1,0)).total he'
  rw [obs_self,orderSize,obs_self,abs_one,norm_zero,add_zero,mul_one] at hi
  rw [show ((1:ℝ),y) = (1,(0:E)) + (0,y) by simp,map_add]
  exact (norm_add_le _ _).trans (add_le_add hi (h.lipschitz_field he ht n x y))

theorem early (hv : VarPath p n e Y 1 V) (ht : t ∈ stepInterval p e) :
    ‖V t‖ ≤ flowCost p l b C e * (‖V (past p e)‖ + stepLength p e * timeLip p l b C) :=
  (Evolution.stability hv he.1.le h.lip_nonneg (timeLip_nn _ _ _ _)
    (fun _ hr => h.time_jac he he' hr n _ _) ht).trans
    (mul_le_mul_of_nonneg_right (h.le_cost ht) (add_nonneg (norm_nonneg _)
      (mul_nonneg (h.stepLength_pos he).le (timeLip_nn _ _ _ _))))

theorem late (hy : Extended p n e (past p e) (last p e) Y)
    (hv : VarPath p n e Y 1 V)
    (hi : Compatible p e (Y (past p e)) (evalForce p n e Y (past p e)) (V (past p e)))
    (ht : t ∈ stepInterval p e) (ht' : 1/2 ≤ t) :
    ‖V t‖ ≤ 2*flowCost p l b C e * (‖Y (past p e)‖ + stepLength p e *
      (2*forceBound p l b C + stepLength p e*timeLip p l b C)) := by
  have hb := (norm_nonneg _).trans (h.norm he ht n 0)
  have hr := timeLip_nn p l b C
  have hd := h.stepLength_pos he
  have hc := h.time_chain he (h.velocity he he' hy hv hi) n
  have hs := Evolution.delay_estimate hv hc hi he.1.le hb hr h.lip_nonneg
    (fun _ ha => h.norm he ha n _) (fun _ ha => h.time_jac he he' ha n _ _) ht
  have hx : 1/2 ≤ t-past p e := by linarith [(past_bounds p h.order e).2]
  have hu : 0 ≤ ‖Y (past p e)‖ + stepLength p e *
      (2*forceBound p l b C + stepLength p e*timeLip p l b C) := by positivity
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.trans
    (mul_le_mul_of_nonneg_right (h.le_cost ht) hu)) zero_le_two)
  linarith only [mul_le_mul_of_nonneg_right hx (norm_nonneg (V t))]

end ForceJets


end FoldManifolds
