module
public import Solution.Cut.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Remote influence on the time derivative and on shifted variations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s i t e : ℝ} {n j l k : ℕ} {x y : E} {z a : ℝ × E} {F : Scalar}
variable {a₁ a₂ : ℝ}

namespace ForceJets
variable (h : ForceJets p l K b C M) (hf : ScalarBudget (l+2) b C F)
  (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e)

include h hf he ht

theorem jac_time (x : E) (a : ℝ) :
    jac p F e t x (a,0) =
      (-e*a) • composeX p (partialScalar F eV) e (cutPoint p e t x) := by
  rw [h.jac_apply hf he ht,cutDiff,compositionD_apply]
  simp only [WithLp.zero_fst,WithLp.zero_snd,map_zero,add_zero,pt_fst,pt_snd]
  rw [mulX_comm p _ 0,← flat_zero,mulX_flat h.order h.length,zero_smul,zero_add,
    mulX_comm p _ (flat _),mulX_flat h.order h.length]

theorem src_remote (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j) (hv : HighPair j (x-y)) :
    |lower p i (composeX p (partialScalar F eV) e (cutPoint p e t x) -
      composeX p (partialScalar F eV) e (cutPoint p e t y)) k| ≤
      remoteScale p k * (2*compositionBound p b C l*cutConstant p.χ) * ‖obs p i (x-y)‖ := by
  have hc := fieldRegion_convex (zero_le_one.trans h.alg.1) b e
  have hh := hv.cutPoint_diff h.cutoff e t
  have hi' := (composition_lines h.order h.length h.alg (hf.partial norm_eV) h.jets e).component
    hc hi.2 (h.mem he ht x) (h.mem he ht y) (fun _ hx =>
      compositionD_remote h.order h.length h.alg (hf.partial norm_eV) h.jets hi hx hk hh)
  exact (hi'.trans (mul_le_mul_of_nonneg_left (cutPoint_lipschitz h.cutoff h.scale hi.2
    _ _ _ _) (remoteLip_nonneg _ _ _ _ _))).trans_eq (by unfold remoteLip; ring)

variable (he' : e ≤ 1)
include he'

theorem distant_time (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j)
    (hv : HighPair j (x-y)) (a : ℝ) :
    |lower p i (jac p F e t x (a,0) - jac p F e t y (a,0)) k| ≤
      remoteScale p k * (2*compositionBound p b C l * cutConstant p.χ) * |a| * ‖x-y‖ := by
  rw [h.jac_time hf he ht,h.jac_time hf he ht,← smul_sub,lower_smul hi.2,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,abs_neg,abs_of_pos he.1]
  have hh := remoteScale_pos p k
  have h₀ := cutConstant_nonneg p.χ
  have h₁ : 0 ≤ compositionBound p b C l := Real.sqrt_nonneg _
  refine (mul_le_mul (mul_le_of_le_one_left (abs_nonneg a) he')
    (h.src_remote hf he ht hi hk hv) (abs_nonneg _) (abs_nonneg _)).trans ?_
  rw [mul_left_comm,mul_assoc _ |a| ‖x-y‖]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_obs_le p hi.2 _)
    (abs_nonneg a)) (by positivity)

end ForceJets

def shiftRemote (p : Data) (l : ℕ) (b C M : ℝ) :=
  jacRemote p l b C M + 2*compositionBound p b C l * cutConstant p.χ

theorem ForceJets.distant (h : ForceJets p l K b C M) (hf : ScalarBudget (l+2) b C F)
    (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e) (he' : e ≤ 1)
    (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j)
    (hv : HighPair j (x-y)) (z : ℝ × E) :
    |lower p i (jac p F e t x z - jac p F e t y z) k| ≤
      remoteScale p k * shiftRemote p l b C M * ‖x-y‖ * orderSize p i z := by
  have hh := remoteScale_pos p k
  have h₀ := cutConstant_nonneg p.χ
  have h₁ : 0 ≤ compositionBound p b C l := Real.sqrt_nonneg _
  have h₂ := h.jacRemote_nn
  have heq (u : E) : jac p F e t u z =
      jac p F e t u (z.1,0) + jac p F e t u (0,z.2) :=
    (congrArg (jac p F e t u) (show z = (z.1,0) + (0,z.2) by simp)).trans (map_add _ _ _)
  rw [heq x,heq y,add_sub_add_comm,lower_add p hi.2,lp.coeFn_add,Pi.add_apply]
  refine (abs_add_le _ _).trans ((add_le_add (h.distant_time hf he ht he' hi hk hv z.1)
    (h.distant_field hf he ht he' hi hk hv z.2)).trans ?_)
  unfold shiftRemote orderSize
  linarith [show 0 ≤ remoteScale p k * jacRemote p l b C M * |z.1| * ‖x-y‖ by positivity,
    show 0 ≤ remoteScale p k * (2*compositionBound p b C l * cutConstant p.χ) * ‖obs p i z.2‖ *
      ‖x-y‖ by positivity]

end FoldManifolds
