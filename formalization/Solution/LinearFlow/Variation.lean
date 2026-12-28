module
public import Solution.LinearFlow.Starter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearized cutoff evolution with independent time and initial perturbations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

variable {a a' : ℝ} {V V' : Path}

def VarPath (p : Data) (n : ℕ) (e : ℝ) (Y : Path) (a : ℝ) (V : Path) :=
  Evolution p pde e (past p e) (last p e) V (fun t => rhsJac p n e t (Y t) (a,V t))

theorem VarPath.cont (hv : VarPath p n e Y a V) : ContinuousOn V (stepInterval p e) := hv.2.1

theorem VarPath.difference (hv : VarPath p n e Y a V) (hv' : VarPath p n e Y a' V') :
    VarPath p n e Y (a-a') (V-V') :=
  (Evolution.difference hv hv').change_source fun _ _ => (map_sub _ _ _).symm

theorem VarPath.scalar (hv : VarPath p n e Y a V) (r : ℝ) :
    VarPath p n e Y (r*a) (r • V) := by
  refine Evolution.change_source (F := r • (fun t => rhsJac p n e t (Y t) (a,V t)))
    ⟨hv.1,continuousOn_const.smul hv.2.1,continuousOn_const.smul hv.2.2.1,
      fun _ _ => ⟨P_pde _,P_pde _⟩,?_⟩ (fun _ _ => (map_smul _ r _).symm)
  intro j
  simp only [Pi.smul_apply,WithLp.smul_fst,WithLp.smul_snd,lp.coeFn_smul,smul_eq_mul]
  exact ⟨(hv.2.2.2.2 j).1.scale r,(hv.2.2.2.2 j).2.scale r⟩

theorem VarPath.add (hv : VarPath p n e Y a V) (hv' : VarPath p n e Y a' V') :
    VarPath p n e Y (a+a') (V+V') := by
  simpa only [neg_smul,one_smul,neg_one_mul,sub_neg_eq_add] using hv.difference (hv'.scalar (-1))

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
include h he

theorem jac_continuous (hy : ContinuousOn Y (stepInterval p e)) (n : ℕ) :
    ContinuousOn (fun t => rhsJac p n e t (Y t)) (stepInterval p e) :=
  fun t ht => ((h.rhs_smooth he ht n (Y t)).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt
    (f := fun r => (r,Y r)) (continuousWithinAt_id.prodMk_nhds (hy t ht))

theorem interval : past p e < last p e :=
  (past_bounds p h.order e).2.trans (div_pos (mul_pos (by norm_num) h.entry) he.1)

theorem variation (hy : ContinuousOn Y (stepInterval p e)) (n : ℕ) (a : ℝ) (x : E) :
    ∃ V, VarPath p n e Y a V ∧ V (past p e) = x := by
  let g := fun t v => rhsJac p n e t (Y t) (a,v)
  have hc : ContinuousOn (Function.uncurry g) (stepInterval p e ×ˢ univ) :=
    ((h.jac_continuous he hy n).comp (continuousOn_fst (s := stepInterval p e ×ˢ (univ : Set E))) fun _ hu => hu.1).clm_apply
      (continuousOn_const.prodMk continuousOn_snd)
  have hk (t : ℝ) (ht : t ∈ stepInterval p e) (v w : E) :
      ‖g t v-g t w‖ ≤ forceLip p l b C * ‖v-w‖ := by
    dsimp only [g]
    rw [← map_sub,Prod.mk_sub_mk,sub_self]
    exact h.lipschitz_field he ht n _ _
  obtain ⟨F,hF,hg⟩ := exists_duhamel p e (h.interval he).le hc h.lip_nonneg hk x
  exact ⟨_,(evolution_of_duhamel p he.1.le (h.interval he).le hF x).change_source
    (fun r hr => hg r hr),duhamel_initial _ _ _ _ _⟩

theorem growth (hv : VarPath p n e Y 0 V) (ht : t ∈ stepInterval p e) :
    ‖V t‖ ≤ Real.exp (forceLip p l b C*(t-past p e)) * ‖V (past p e)‖ :=
  Evolution.gain hv he.1.le h.lip_nonneg (fun _ hr => h.lipschitz_field he hr n _ _) ht

theorem unique (hv : VarPath p n e Y a V) (hv' : VarPath p n e Y a V')
    (hi : V (past p e) = V' (past p e)) : EqOn V V' (stepInterval p e) := by
  intro t ht
  have hd := hv.difference hv'
  rw [sub_self] at hd
  have heq := h.growth he hd ht
  rw [Pi.sub_apply,Pi.sub_apply,hi,sub_self,norm_zero,mul_zero] at heq
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm heq (norm_nonneg _)))

theorem weak (hv : VarPath p n e Y 0 V) (hs : s ∈ Icc (-p.h) p.h)
    (ht : t ∈ stepInterval p e) :
    ‖obs p s (V t)‖ ≤ Real.exp (forceLip p l b C*(t-past p e)) * ‖obs p s (V (past p e))‖ := by
  refine (Evolution.observed hv hs.2).gain he.1.le h.lip_nonneg (fun r hr => ?_) ht
  have hi := h.field he hr hs n (Y r) (V r)
  rw [forceLip,mul_assoc,add_mul,one_mul]
  exact (pair_norm_le _).trans (add_le_add hi.1 (hi.2.trans
    (mul_le_mul_of_nonneg_right he.2 (mul_nonneg (cutLip_nonneg _ _ _ _) (norm_nonneg _)))))

end ForceJets


end FoldManifolds
