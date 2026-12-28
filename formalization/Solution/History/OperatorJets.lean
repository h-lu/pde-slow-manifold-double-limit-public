module
public import Solution.History.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From uniform directional estimates to Fréchet derivatives in operator norm
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Set V} {σ α β M N : ℝ} {x z : V} {k : ℕ} {f g : V → ℝ → Y}

def UniformJet (S : Set V) (k : ℕ) (M : ℝ) (u : V → Y) :=
  HistJet S 0 k 0 M (fun x _ => u x)

namespace UniformJet
variable {u : V → Y} {a : V → Y →L[ℝ] Z}

theorem bound (h : UniformJet S k M u) (hx : x ∈ S) : ‖u x‖ ≤ M := by
  simpa [historyWeight] using (HistJet.base h hx).bound 0

theorem diff (h : UniformJet S k M u) (hx : x ∈ S) (hz : z ∈ S) :
    ‖u z-u x‖ ≤ M*‖z-x‖ := by
  simpa [historyWeight] using (HistJet.diff h hx hz).bound 0

theorem first (ho : IsOpen S) (h : UniformJet S (k+1) M u) :
    (∀ x ∈ S, HasFDerivAt u (fderiv ℝ u x) x) ∧
    ∀ d, UniformJet S k (M*‖d‖) (fun x => fderiv ℝ u x d) := by
  obtain ⟨_,A,ha,hd⟩ := h
  have he (x) (hx : x ∈ S) (t) : fderiv ℝ u x = A x t := (ha x hx t).fderiv
  refine ⟨fun x hx => by rw [he x hx 0]; exact ha x hx 0,fun d => ?_⟩
  have hr := hd d
  rw [zero_add] at hr
  exact hr.congr ho (fun x hx => funext fun t => congrArg (fun T : V →L[ℝ] Y => T d) (he x hx t).symm)

theorem first_bounds (ho : IsOpen S) (hc : Convex ℝ S)
    (h : UniformJet S (k+1) M u) (hx : x ∈ S) :
    ‖fderiv ℝ u x‖ ≤ M ∧ ∀ z ∈ S, ‖u z-u x-fderiv ℝ u x (z-x)‖ ≤ M*‖z-x‖^2 := by
  obtain ⟨ha,hd⟩ := h.first ho
  have hm := HistJet.nn h
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hm (fun d => (hd d).bound hx),
    fun z hz => quadratic_remainder hc hx hz hm ha (fun y hy => ?_)⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hm (norm_nonneg _))
  intro d
  rw [sub_apply,mul_right_comm]; exact (hd d).diff hx hy

theorem lift (ho : IsOpen S) (hc : Convex ℝ S) (hm : 0 ≤ M)
    (h : ∀ b, UniformJet S k (M*‖b‖) (fun x => a x b)) : UniformJet S k M a := by
  induction k generalizing M a with
  | zero =>
    refine ⟨hm,fun x hx => ⟨continuous_const,hm,fun t => ?_⟩,fun x hx z hz =>
      ⟨continuous_const,mul_nonneg hm (norm_nonneg _),fun t => ?_⟩⟩
    · simpa [historyWeight] using ContinuousLinearMap.opNorm_le_bound (a x) hm
        (fun b => (h b).bound hx)
    · simp only [historyWeight,neg_zero,zero_add,zero_mul,Real.exp_zero,mul_one,Pi.sub_apply]
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hm (norm_nonneg _))
      intro b
      rw [sub_apply,mul_right_comm]
      exact (h b).diff hx hz
  | succ k ih =>
    have hb := ih hm (fun b => HistJet.weaken (h b))
    have ha (x) (hx : x ∈ S) :=
      hasFDerivAt_clm_of_apply (u := a) ho hx (fun b => ((h b).first ho).1 x hx)
        (M := M) (fun b => ((h b).first_bounds ho hc hx).1)
        (fun z hz b => by rw [mul_right_comm]; exact ((h b).first_bounds ho hc hx).2 z hz) hm
    refine ⟨HistJet.lip hb,fun x _ => fderiv ℝ a x,fun x hx _ => (ha x hx).1,fun d => ?_⟩
    rw [zero_add]
    refine ih (a := fun x => fderiv ℝ a x d) (mul_nonneg hm (norm_nonneg _)) (fun b => ?_)
    rw [mul_right_comm]
    exact HistJet.congr (((h b).first ho).2 d) ho fun x hx =>
      funext fun _ => ((ha x hx).2 d b).symm

theorem derivative (ho : IsOpen S) (hc : Convex ℝ S) (h : UniformJet S (k+1) M u) :
    UniformJet S k M (fderiv ℝ u) :=
  lift ho hc (HistJet.nn h) (h.first ho).2

theorem smooth (ho : IsOpen S) (hc : Convex ℝ S) (h : UniformJet S k M u) (hx : x ∈ S) :
    ContDiffAt ℝ k u x ∧ ∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i u x‖ ≤ M := by
  induction k generalizing Y with
  | zero =>
    have hl : LipschitzOnWith ⟨M,HistJet.nn h⟩ u S := LipschitzOnWith.of_dist_le_mul
      fun x hx z hz => by rw [dist_eq_norm,dist_eq_norm]; exact h.diff hz hx
    rw [Nat.cast_zero,contDiffAt_zero]
    refine ⟨⟨S,ho.mem_nhds hx,hl.continuousOn⟩,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero]; exact h.bound hx
  | succ k ih =>
    obtain ⟨hd,hm⟩ := ih (h.derivative ho hc)
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨⟨_,⟨S,ho.mem_nhds hx,(h.first ho).1⟩,hd⟩,fun i hi => ?_⟩
    cases i with
    | zero => rw [norm_iteratedFDeriv_zero]; exact h.bound hx
    | succ i => rw [← norm_iteratedFDeriv_fderiv]; exact hm i (Nat.le_of_succ_le_succ hi)

end UniformJet

end FoldManifolds
