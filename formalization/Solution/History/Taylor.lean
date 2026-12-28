module
public import Solution.History.JetOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Taylor remainders and operator-valued differentiability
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

theorem quadratic_remainder {u : V → Y} {A : V → V →L[ℝ] Y} (hc : Convex ℝ S)
    (hx : x ∈ S) (hz : z ∈ S) (hm : 0 ≤ M)
    (ha : ∀ y ∈ S, HasFDerivAt u (A y) y)
    (hl : ∀ y ∈ S, ‖A y-A x‖ ≤ M*‖y-x‖) :
    ‖u z - u x - A x (z-x)‖ ≤ M*‖z-x‖^2 := by
  have hh := (hc.inter (convex_closedBall x ‖z-x‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (s := S ∩ closedBall x ‖z-x‖) (f := fun y => u y - A x y) (f' := fun y => A y-A x) (C := M*‖z-x‖)
    (fun y hy => ((ha _ hy.1).sub (A x).hasFDerivAt).hasFDerivWithinAt)
    (fun y hy => (hl y hy.1).trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall,dist_eq_norm] using hy.2) hm))
    ⟨hx,mem_closedBall_self (norm_nonneg _)⟩ ⟨hz,by rw [mem_closedBall,dist_eq_norm]⟩
  rw [map_sub,sub_sub_sub_comm,sq,← mul_assoc]
  exact hh

theorem derivative_of_quadratic {u : V → Y} {A : V →L[ℝ] Y}
    (h : ∀ᶠ z in 𝓝 x, ‖u z-u x-A (z-x)‖ ≤ M*‖z-x‖^2) : HasFDerivAt u A x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun z => M*‖z-x‖) (𝓝 x) (𝓝 0) := by
    simpa using! (continuous_const.mul (continuous_id'.sub (continuous_const (y := x))).norm :
      Continuous (fun z => M*‖z-x‖)).tendsto x
  filter_upwards [h,ht.eventually (gt_mem_nhds hc)] with z hz he
  rw [sq,← mul_assoc] at hz
  exact hz.trans (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))

theorem HistJet.remainder {A : V → ℝ → V →L[ℝ] Y} (hc : Convex ℝ S)
    (hx : x ∈ S) (hz : z ∈ S) (hm : 0 ≤ M)
    (hb : ∀ y ∈ S, Continuous (f y))
    (ha : ∀ y ∈ S, ∀ t, HasFDerivAt (fun w => f w t) (A y t) y)
    (hd : ∀ d, HistJet S σ k (α+σ) (M*‖d‖) (fun x t => A x t d)) :
    HistBound (α+σ+σ) (M*‖z-x‖^2) (f z - f x - fun t => A x t (z-x)) := by
  refine ⟨((hb z hz).sub (hb x hx)).sub (((hd (z-x)).base hx).cont),
    mul_nonneg hm (sq_nonneg _),fun t => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,mul_right_comm]
  have hn := mul_nonneg hm (historyWeight_pos (α+σ+σ) t).le
  refine quadratic_remainder (u := fun y => f y t) (A := fun y => A y t)
    hc hx hz hn (fun y hy => ha y hy t) (fun y hy => ?_)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hn (norm_nonneg _))
  intro d
  exact (((hd d).diff hx hy).bound t).trans_eq (by ring)

theorem hasFDerivAt_clm_of_apply {u : V → Y →L[ℝ] Z} {A : Y → V →L[ℝ] Z}
    (ho : IsOpen S) (hx : x ∈ S)
    (ha : ∀ b, HasFDerivAt (fun y => u y b) (A b) x)
    (hb : ∀ b, ‖A b‖ ≤ M*‖b‖)
    (hr : ∀ z ∈ S, ∀ b, ‖u z b-u x b-A b (z-x)‖ ≤ N*‖z-x‖^2*‖b‖)
    (hn : 0 ≤ N) :
    HasFDerivAt u (fderiv ℝ u x) x ∧ ∀ d b, fderiv ℝ u x d b = A b d := by
  let a : Y →ₗ[ℝ] V →L[ℝ] Z :=
    { toFun := A
      map_add' := fun b c => (ha (b+c)).unique (by
        simpa only [map_add,Pi.add_def] using (ha b).add (ha c))
      map_smul' := fun c b => (ha (c • b)).unique (by
        simpa only [map_smul,Pi.smul_def,RingHom.id_apply] using (ha b).const_smul c) }
  let T := (a.mkContinuous M hb).flip
  have ht : HasFDerivAt u T x := by
    apply derivative_of_quadratic (M := N)
    filter_upwards [ho.mem_nhds hx] with z hz
    exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hn (sq_nonneg _)) (hr z hz)
  rw [ht.fderiv]
  exact ⟨ht,fun _ _ => rfl⟩

end FoldManifolds
