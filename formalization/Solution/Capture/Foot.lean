module
public import Solution.Delay.Window
public import Solution.Alignment.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The physical state and the point at the same mean and slow field on the frozen graph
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

def footCL := parTime ∘L aMeanCL + parLabel ∘L slowCL

theorem footCL_apply (x : E) : footCL x = par (aMean x) x.snd := by
  change par (aMean x) 0 + par 0 x.snd = _
  rw [par_add,add_zero,zero_add]

namespace FrozenPlan
variable (F₀ : FrozenPlan p K)

def foot (n : ℕ) (w : E) := F₀.point n (footCL w)
def gap (n : ℕ) (w : E) := Q w.fst - F₀.G n (footCL w)

theorem foot_fst (n : ℕ) (w : E) : (F₀.foot n w).fst = flat (aMean w)+F₀.G n (footCL w) := by
  simp [foot,point,footCL_apply]

theorem foot_snd (n : ℕ) (w : E) : (F₀.foot n w).snd = w.snd := by
  simp [foot,point,footCL_apply]

theorem gap_eq (n : ℕ) (w : E) : w.fst-(F₀.foot n w).fst = F₀.gap n w := by
  rw [foot_fst,← sub_sub,gap,Q,P_one]; rfl

theorem gap_dist (n : ℕ) (w : E) : ‖w-F₀.foot n w‖ = ‖F₀.gap n w‖ := by
  rw [show w - F₀.foot n w = pt (F₀.gap n w) 0 by
    change pt w.fst w.snd - pt (F₀.foot n w).fst (F₀.foot n w).snd = _
    rw [pt_sub,foot_snd,sub_self,gap_eq],pt_fast_norm]

theorem foot_label (hv : |bMean w| ≤ p.b) (hz : ‖Q w.snd‖ < F₀.Z) :
    footCL w ∈ slowPatch F₀.V₁ F₀.Z := by
  rw [footCL_apply]
  exact ⟨hv.trans_lt (F₀.vertical.trans F₀.vroom),hz⟩

theorem foot_mean (n : ℕ) (hx : footCL w ∈ slowPatch F₀.V₁ F₀.Z) :
    aMean (F₀.foot n w) = aMean w := by
  rw [aMean,foot_fst,lp.coeFn_add,Pi.add_apply,F₀.graph_mean n hx,add_zero,flat_apply,
    ite_eq_left (rfl : (0:ℕ) = 0)]

theorem gap_centered (n : ℕ) (hx : footCL w ∈ slowPatch F₀.V₁ F₀.Z) :
    F₀.gap n w 0 = 0 := by
  rw [← gap_eq,lp.coeFn_sub,Pi.sub_apply]
  exact sub_eq_zero.mpr (F₀.foot_mean n hx).symm

theorem foot_wave (n : ℕ) (hx : footCL w ∈ slowPatch F₀.V₁ F₀.Z) :
    waveSize (F₀.foot n w) ≤ (F₀.C+1)*‖Q w.snd‖ := by
  rw [waveSize,foot_snd,Q,P_one,show (F₀.foot n w).fst 0 = aMean w from F₀.foot_mean _ hx,
    foot_fst,add_sub_cancel_left,add_mul,one_mul]
  have hi := F₀.graph_bound n hx
  rw [footCL_apply,par_snd] at hi
  rw [footCL_apply]
  exact add_le_add hi le_rfl

theorem foot_diff (n : ℕ) (hx : footCL w ∈ slowPatch F₀.V₁ F₀.Z)
    (hy : footCL w' ∈ slowPatch F₀.V₁ F₀.Z) :
    ‖F₀.foot n w - F₀.foot n w'‖ ≤ (F₀.C+1)*(|aMean w-aMean w'|+‖w.snd-w'.snd‖) := by
  have hi := (F₀.graph_jets n).diff (slowPatch_convex _ _) hy hx
  have hh : ‖footCL w-footCL w'‖ ≤ |aMean w-aMean w'|+‖w.snd-w'.snd‖ := by
    rw [footCL_apply,footCL_apply,par_sub]
    exact norm_par_le _ _
  have hc := hi.trans (mul_le_mul_of_nonneg_left hh (F₀.graph_jets n).nn)
  refine (pair_norm_le _).trans ?_
  rw [fast_sub,slow_sub,foot_snd,foot_snd,foot_fst,foot_fst,add_sub_add_comm,
    ← show flat (aMean w-aMean w') = flat (aMean w)-flat (aMean w') from flatLI.map_sub _ _]
  have ht := norm_add_le (flat (aMean w-aMean w')) (F₀.G n (footCL w)-F₀.G n (footCL w'))
  rw [norm_flat] at ht
  linarith

end FrozenPlan

end FoldManifolds
