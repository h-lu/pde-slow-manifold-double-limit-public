module
public import Solution.Starter.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational estimates from either entrance time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

def launchSpan (p : Data) (e τ : ℝ) := Icc τ (last p e)

structure LaunchTime (p : Data) (e τ : ℝ) : Prop where
  small : e ∈ Ioc 0 p.b
  one : e ≤ 1
  start : τ ∈ Icc (past p e) 0

theorem LaunchTime.range (h : LaunchTime p e τ) : launchSpan p e τ ⊆ stepInterval p e :=
  Icc_subset_Icc_left h.start.1

theorem LaunchTime.length (h : LaunchTime p e τ) : τ < last p e :=
  h.start.2.trans_lt (div_pos (mul_pos (by norm_num) (h.small.1.trans_le h.small.2)) h.small.1)

def Pulse (p : Data) (n : ℕ) (e τ : ℝ) (Y : Path) (a : ℝ) (V : Path) :=
  Evolution p pde e τ (last p e) V (fun t => rhsJac p n e t (Y t) (a,V t))

theorem Pulse.cont (hv : Pulse p n e τ Y a V) : ContinuousOn V (launchSpan p e τ) := hv.2.1

theorem Pulse.congr (hv : Pulse p n e τ Y a V) (hz : EqOn V G (launchSpan p e τ)) :
    Pulse p n e τ Y a G :=
  (Evolution.congr_path hv hz).change_source (fun _ ht => by dsimp only; rw [hz ht])

namespace LaunchTime
variable (d : LaunchTime p e τ) (h : ForceJets p l K b C M)
include d h

theorem cost (ht : t ∈ launchSpan p e τ) :
    Real.exp (forceLip p l b C*(t-τ)) ≤ flowCost p l b C e :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 d.start.1) h.lip_nonneg)

theorem depend (hy : Extended p n e τ (last p e) Y) (hz : Extended p n e τ (last p e) Z)
    (ht : t ∈ launchSpan p e τ) :
    ‖Y t-Z t‖ ≤ flowCost p l b C e * ‖Y τ-Z τ‖ := by
  refine ((hy.evolution.full.difference hz.evolution.full).gain d.small.1.le h.lip_nonneg
    (fun r hr => h.strong d.small (d.range hr) n _ _) ht).trans ?_
  exact mul_le_mul_of_nonneg_right (d.cost h ht) (norm_nonneg _)

theorem residual (hv : Evolution p pde e τ (last p e) V F)
    (hr : 0 ≤ R) (hF : ∀ t ∈ launchSpan p e τ,
       ‖F t - rhsJac p n e t (Y t) (0,V t)‖ ≤ R) (ht : t ∈ launchSpan p e τ) :
    ‖V t‖ ≤ flowCost p l b C e * (‖V τ‖ + stepLength p e*R) := by
  refine (hv.stability d.small.1.le h.lip_nonneg hr (fun r h₁ => ?_) ht).trans
    (mul_le_mul (d.cost h ht) (add_le_add_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left d.start.1 _) hr) _) (add_nonneg (norm_nonneg _)
        (mul_nonneg (sub_nonneg.mpr d.length.le) hr)) (flowCost_pos _ _ _ _ _).le)
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (hF r h₁) (h.lipschitz_field d.small (d.range h₁) n _ _))

theorem uniform (hv : Pulse p n e τ Y 0 V) (ht : t ∈ launchSpan p e τ) :
    ‖V t‖ ≤ flowCost p l b C e * ‖V τ‖ := by
  simpa using d.residual h (Y := Y) (n := n) hv le_rfl
    (fun _ _ => by simp) ht

theorem jacobian (hy : ContinuousOn Y (launchSpan p e τ)) (n : ℕ) :
    ContinuousOn (fun t => rhsJac p n e t (Y t)) (launchSpan p e τ) :=
  fun t ht => ((h.rhs_smooth d.small (d.range ht) n (Y t)).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt
    (f := fun r => (r,Y r)) (continuousWithinAt_id.prodMk_nhds (hy t ht))

theorem pulse (hy : ContinuousOn Y (launchSpan p e τ)) (n : ℕ) (a : ℝ) (x : E) :
    ∃ V, Pulse p n e τ Y a V ∧ V τ = x := by
  let g := fun t v => rhsJac p n e t (Y t) (a,v)
  have hc : ContinuousOn (Function.uncurry g) (launchSpan p e τ ×ˢ univ) :=
    ((d.jacobian h hy n).comp (continuousOn_fst (s := launchSpan p e τ ×ˢ (univ : Set E))) fun _ hu => hu.1).clm_apply
      (continuousOn_const.prodMk continuousOn_snd)
  have hk (t : ℝ) (ht : t ∈ launchSpan p e τ) (v w : E) :
      ‖g t v-g t w‖ ≤ forceLip p l b C * ‖v-w‖ := by
    dsimp only [g]
    rw [← map_sub,Prod.mk_sub_mk,sub_self]
    exact h.lipschitz_field d.small (d.range ht) n _ _
  obtain ⟨F,hF,hg⟩ := exists_duhamel p e d.length.le hc h.lip_nonneg hk x
  exact ⟨_,(evolution_of_duhamel p d.small.1.le d.length.le hF x).change_source
    (fun r hr => hg r hr),duhamel_initial _ _ _ _ _⟩

end LaunchTime

end FoldManifolds

