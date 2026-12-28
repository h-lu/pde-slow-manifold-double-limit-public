module
public import Solution.Spectral.Maps
public import Solution.Spectral.Weights
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded diagonal operators and strong continuity in the Fourier model
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {c : ℕ → ℝ} {B : ℝ}

def diagonal (c : ℕ → ℝ) (u : X) := pack fun j => c j*u j

theorem diagonal_apply (hc : ∀ j, |c j| ≤ B) (u : X) (j : ℕ) :
    diagonal c u j = c j*u j := by
  apply pack_apply
  refine (lp.memℓp (B • u)).mono' fun k => ?_
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hc k).trans (le_abs_self _)) (abs_nonneg _)

theorem diagonal_norm_le (hc : ∀ j, |c j| ≤ B) (u : X) :
    ‖diagonal c u‖ ≤ B * ‖u‖ := by
  refine norm_le_of_coords_mul ((abs_nonneg _).trans (hc 0)) fun j => ?_
  rw [diagonal_apply hc,abs_mul]
  exact mul_le_mul_of_nonneg_right (hc j) (abs_nonneg _)

def diagonalCL (hc : ∀ j, |c j| ≤ B) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := diagonal c
      map_add' := fun u v => eq_of_coords fun j => by simp [diagonal_apply hc,mul_add]
      map_smul' := fun a u => eq_of_coords fun j => by simp [diagonal_apply hc,mul_left_comm] }
    B (diagonal_norm_le hc)

theorem diagonal_sub (hc : ∀ j, |c j| ≤ B) (u v : X) :
    diagonal c (u-v) = diagonal c u - diagonal c v := (diagonalCL hc).map_sub _ _

theorem diagonal_tendsto {T : Type*} {U : Filter T} {a : T → ℕ → ℝ}
    (hc : ∀ j, |c j| ≤ B) (ha : ∀ᶠ t in U, ∀ j, |a t j| ≤ B)
    (ht : ∀ j, Tendsto (fun t => a t j) U (𝓝 (c j))) (u : X) :
    Tendsto (fun t => diagonal (a t) u) U (𝓝 (diagonal c u)) := by
  let f := fun t j => ((a t j - c j)*u j)^2
  have h : Tendsto (fun t => ∑' j, f t j) U (𝓝 (∑' _j : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence ((hasSum_sq u).summable.mul_left ((2*B)^2))
    · intro j
      simpa only [sub_self,zero_mul,zero_pow (by decide : 2 ≠ 0)] using
        (((ht j).sub_const (c j)).mul_const (u j)).pow 2
    · filter_upwards [ha] with t hB
      intro j
      dsimp only [f]
      rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
      refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
      exact (abs_sub _ _).trans ((add_le_add (hB j) (hc j)).trans
        (by rw [two_mul]; exact le_abs_self _))
  rw [tsum_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr' ?_
  filter_upwards [ha] with t hB
  have he := hasSum_sq (diagonal (a t) u - diagonal c u)
  simp only [lp.coeFn_sub,Pi.sub_apply,diagonal_apply hB,diagonal_apply hc,← sub_mul] at he
  exact (congrArg Real.sqrt he.tsum_eq).trans (Real.sqrt_sq (norm_nonneg _))

theorem continuous_diagonal {T : Type*} [TopologicalSpace T] {a : T → ℕ → ℝ}
    (hb : ∀ t j, |a t j| ≤ B) (hc : ∀ j, Continuous (fun t => a t j)) :
    Continuous (fun v : T × X => diagonal (a v.1) v.2) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have ht : Tendsto (fun w : T × X => diagonal (a w.1) v.2) (𝓝 v) (𝓝 (diagonal (a v.1) v.2)) :=
    diagonal_tendsto (hb _) (Eventually.of_forall fun _ => hb _) (fun j =>
      ((hc j).comp continuous_fst).continuousAt) _
  have h := ((continuous_snd.tendsto v).sub_const v.2).norm.const_mul B
  simp only [sub_self,norm_zero,mul_zero] at h
  have hm := h.add (tendsto_iff_norm_sub_tendsto_zero.mp ht)
  rw [add_zero] at hm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) hm
  apply (norm_sub_le_norm_sub_add_norm_sub _ (diagonal (a w.1) v.2) _).trans
  rw [← diagonal_sub (hb _)]
  exact add_le_add (diagonal_norm_le (hb _) _) le_rfl


end FoldManifolds
