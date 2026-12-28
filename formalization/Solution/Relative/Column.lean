module
public import Solution.Relative.Series
public import Solution.Plane.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The derivative before the high increments, including the slow mean
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}

def baseColumn (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (x : D) : Col :=
  fderiv ℝ (starterMap p n e f) x + timeCL.smulRight (pt 0 (flat (-e)))

theorem baseColumn_apply (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (x u : D) :
    baseColumn p n e f x u =
      fderiv ℝ (starterMap p n e f) x u + u.fst • pt 0 (flat (-e)) := rfl

theorem baseColumn_label (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (x : D) (v : W) :
    baseColumn p n e f x (par 0 v) =
      fderiv ℝ (starterMap p n e f) x (par 0 v) := by
  rw [baseColumn_apply,par_fst,zero_smul,add_zero]

namespace RecoveryPlan
variable (q : RecoveryPlan p l n K b C M e H N E₀ δ S) (hx : x ∈ jetDomain p e)
include q hx

theorem starter_diff : DifferentiableAt ℝ (starterMap p n e (S.m e n)) x :=
  (q.base.smooth _ (wide_step hx.1) _ hx.1.2).differentiableAt one_ne_zero

theorem starter_mean (u : D) :
    bMeanCL (fderiv ℝ (starterMap p n e (S.m e n)) x u) = 0 := by
  have hd := bMeanCL.hasFDerivAt.comp x (q.starter_diff hx).hasFDerivAt
  have he : (fun _ : D => (0:ℝ)) =ᶠ[𝓝 x] bMeanCL ∘ starterMap p n e (S.m e n) := by
    filter_upwards [(wide_open p e).eventually_mem hx.1] with y hy
    exact ((q.seed.lift hy.2).1.fluc (wide_step hy)).2.symm
  have hu := (hd.congr_of_eventuallyEq he).unique (hasFDerivAt_const (0:ℝ) x (𝕜 := ℝ))
  exact DFunLike.congr_fun hu u

theorem base_mean (u : D) :
    e*|u.fst| ≤ ‖baseColumn p n e (S.m e n) x u‖ := by
  have he : bMeanCL (baseColumn p n e (S.m e n) x u) = u.fst*(-e) := by
    rw [baseColumn_apply,map_add,q.starter_mean hx,map_smul,zero_add,smul_eq_mul]
    change _ * flat (-e) 0 = _
    simp
  have hh := (coord_le (baseColumn p n e (S.m e n) x u).snd 0).trans (WithLp.norm_snd_le _ _)
  change |bMeanCL (baseColumn p n e (S.m e n) x u)| ≤ _ at hh
  rwa [he,abs_mul,abs_neg,abs_of_pos q.chain.parameter.1,mul_comm] at hh

theorem from_base (hu : activeLow p n e u.snd = u.snd) :
    fderiv ℝ (lift n (S.m e n).ψ) x u = baseColumn p n e (S.m e n) x u +
      fderiv ℝ (remainder p n e (S.m e n) (J p e)) x u := by
  let f := S.m e n
  let A := slowAxis ∘L (labelCL - activeLow p n e ∘L labelCL)
  have hc : HasFDerivAt (fun y : D => meanPath p e y.fst)
      (timeCL.smulRight (pt 0 (flat (-e)))) x :=
    (meanPath_derive p e x.fst).hasFDerivAt.comp x timeCL.hasFDerivAt
  have hd := ((((q.starter_diff hx).hasFDerivAt.add
    ((q.remainder_smooth hx (J p e)).differentiableAt one_ne_zero).hasFDerivAt).add hc).add
      A.hasFDerivAt)
  have he : lift n f.ψ =ᶠ[𝓝 x] (fun y => starterMap p n e f y +
      remainder p n e f (J p e) y + meanPath p e y.fst + A y) :=
    ((wide_open p e).eventually_mem hx.1).mono fun y hy => q.wide.lift_start hy
  have ha : A u = 0 := by
    change slowAxis (u.snd-activeLow p n e u.snd) = _
    rw [hu,sub_self,map_zero]
  rw [(hd.congr_of_eventuallyEq he).fderiv,add_apply,add_apply,add_apply,ha,add_zero,
    add_right_comm,baseColumn_apply]
  rfl

theorem base_time (ht : 1 ≤ x.fst) :
    ‖baseColumn p n e (S.m e n) x (par 1 0)‖ ≤ E₀+1 := by
  have hv := activeLow_mem n e hx.1.2
  have hh := (q.base _ hv.1 hv.2 _ (wide_step hx.1)).2.2.1 (by linarith)
  rw [baseColumn_apply,par_fst,one_smul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [show x = par x.fst x.snd from rfl,starter_derivative q.base.smooth hx.1.2 (wide_step hx.1)]
    simpa only [par_fst,par_snd,map_zero] using hh
  simpa [abs_of_pos q.chain.parameter.1] using (q.chain.initial.parameter.2.trans (by norm_num : (1:ℝ)/16 ≤ 1))

end RecoveryPlan

end FoldManifolds
