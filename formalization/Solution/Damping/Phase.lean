module
public import Solution.Damping.Partial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant fields and fluctuation bounds for both physical sources
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}

def waveSize (x : E) := ‖Q x.fst‖ + ‖Q x.snd‖

theorem waveSize_cont : Continuous waveSize :=
  (removeCL.continuous.comp fastCL.continuous).norm.add
    (removeCL.continuous.comp slowCL.continuous).norm

theorem waveSize_nn (x : E) : 0 ≤ waveSize x := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem wave_fast (x : E) : ‖Q x.fst‖ ≤ waveSize x := le_add_of_nonneg_right (norm_nonneg _)
theorem wave_slow (x : E) : ‖Q x.snd‖ ≤ waveSize x := le_add_of_nonneg_left (norm_nonneg _)

theorem split_norm (x : X) : ‖x‖ ≤ |x 0|+‖Q x‖ := by
  have hi := norm_le_norm_sub_add x (P 1 x)
  rw [P_one,norm_flat,add_comm] at hi
  rw [Q,P_one]
  exact hi

theorem wave_bound (x : E) :
    ‖x - flatPair (aMean x) (bMean x)‖ ≤ waveSize x := by
  refine (pair_norm_le _).trans ?_
  rw [waveSize,fast_sub,slow_sub,flatPair,pt_fst,pt_snd,Q,Q,P_one,P_one]
  exact le_rfl

theorem flat_distance (a v a' v' : ℝ) :
    ‖flatPair a v - flatPair a' v'‖ ≤ |a-a'|+|v-v'| := by
  rw [flatPair,flatPair,pt_sub]
  refine (norm_pt_le _ _).trans ?_
  rw [← show flat (a-a') = flat a-flat a' from flatLI.map_sub _ _,
    ← show flat (v-v') = flat v-flat v' from flatLI.map_sub _ _,norm_flat,norm_flat]

theorem source.slow_Q (h : source p n e x y) :
    Q y.snd = e • Q (P n (composeX p p.R.g e x)) := by
  apply eq_of_coords
  intro j
  simp only [Q_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,P_apply,composeX,
    pack_apply h.1.2.1,(h.2 j).2,slow]
  split <;> simp

theorem projected_Q_flat (n : ℕ) (x : X) (a : ℝ) :
    ‖Q (P n x)‖ ≤ ‖x-flat a‖ := by
  have hh := (norm_Q_le (P n (x-flat a))).trans (norm_P_le _ _)
  rwa [P_sub,P_flat,Q_sub,show Q (flat a) = 0 by simp [Q],sub_zero] at hh

namespace CutDomain
variable (h : CutDomain p l K b C)
include h

theorem region (he : |e| ≤ p.b) (hx : ‖x.fst‖ ≤ 2*p.d)
    (hy : ‖x.snd‖ ≤ 2*p.b+2*p.d) : x ∈ fieldRegion K b e := by
  have hk := h.alg.1
  have hv := h.entry
  have hd := h.scale
  refine ⟨(mul_le_mul_of_nonneg_left (show ‖x.fst‖ ≤ 2*p.b+2*p.d by linarith)
    (zero_le_one.trans hk)).trans_lt h.margin,
    (mul_le_mul_of_nonneg_left hy (zero_le_one.trans hk)).trans_lt h.margin,?_⟩
  exact (he.trans (show p.b ≤ 2*p.b+2*p.d by linarith)).trans
    ((le_mul_of_one_le_left (by positivity) hk).trans h.margin.le)

theorem flat_region (he : |e| ≤ p.b) (ha : |a| ≤ p.d) (hv : |v| ≤ 2*p.b) :
    flatPair a v ∈ fieldRegion K b e := by
  have hd := h.scale
  apply h.region he <;> simp only [flatPair,pt_fst,pt_snd,norm_flat] <;> linarith

theorem point_region (he : |e| ≤ p.b) (ha : |aMean x| ≤ p.d) (hv : |bMean x| ≤ 2*p.b)
    (hw : waveSize x ≤ p.d) : x ∈ fieldRegion K b e := by
  apply h.region he
  · exact (split_norm _).trans (by change |aMean x|+_ ≤ _; linarith [wave_fast x])
  · exact (split_norm _).trans (by change |bMean x|+_ ≤ _; linarith [wave_slow x,h.scale])

theorem scalar_box (he : |e| ≤ p.b) (ha : |a| ≤ p.d) (hv : |v| ≤ 2*p.b) :
    (a,v,e) ∈ closedBall (0:BoxPoint) b := by
  have hh := h.flat_region he ha hv
  obtain ⟨hu,hz,hh'⟩ := hh
  simp only [flatPair,pt_fst,pt_snd,norm_flat] at hu hz
  rw [mem_closedBall,dist_eq_norm,sub_zero,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact max_le ((le_mul_of_one_le_left (abs_nonneg _) h.alg.1).trans hu.le)
    (max_le ((le_mul_of_one_le_left (abs_nonneg _) h.alg.1).trans hz.le) hh')

end CutDomain



theorem parameter_distance (a v e : ℝ) : ‖((a,v,e):BoxPoint)-(a,v,0)‖ = |e| := by
  simp [Prod.norm_def,Real.norm_eq_abs]

namespace CutDomain
variable (h : CutDomain p l K b C)
include h

theorem scalar_parameter (hf : ScalarBudget (l+1) b C F)
    (he : |e| ≤ p.b) (ha : |a| ≤ p.d) (hv : |v| ≤ 2*p.b) :
    |F (a,v,e)-F (a,v,0)| ≤ C*|e| := by
  have hi := hf.lipschitz (Nat.succ_pos _) (h.scalar_box he ha hv)
    (h.scalar_box (by simpa using h.entry.le : |(0:ℝ)| ≤ p.b) ha hv)
  rwa [parameter_distance] at hi

end CutDomain


end FoldManifolds
