module
public import Solution.Mixed.Operator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A contractive iterate and a sharp bound at every observation order
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {j n l : ℕ} {e τ i K b C L R A H D x z : ℝ} {Z : Path}
  {y w : StepPath p e}

theorem geometric_zero : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem StepGate.path_all (g : StepGate p e j L R H D) (hτ : τ ∈ stepInterval p e)
    (hi : i ≤ p.h) (y : StepPath p e) :
    PathBound p e j L D τ i (‖y‖/otherWeight D j) y := by
  have hp := g.weight_other.1
  intro t
  refine g.ball_of_small (by positivity) hτ t.property ?_
  rw [div_mul_cancel₀ _ hp.ne']
  exact (norm_obs_le _ hi _).trans (y.norm_coe_le_norm _)

theorem StepGate.path_norm (g : StepGate p e j L R H D) (hτ : τ ∈ stepInterval p e)
    (hA : 0 ≤ A) (h : PathBound p e j L D τ p.h A y) : ‖y‖ ≤ 4*A*H := by
  have := zero_lt_one.trans_le g.H_one
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  simpa only [obs_self] using (h t).uniform g hA hτ t.property

variable (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
  (g : StepGate p e j (forceLip p l b C) (remoteBase p l b C e) H D)
  (hτ : τ ∈ stepInterval p e) (hz : ContinuousOn Z (stepInterval p e))
include h he g hτ hz

theorem CutDomain.iterate_bound (n : ℕ) (x : ℝ) (y w : StepPath p e) (m : ℕ) :
    let T := mixMap g.span n τ j Z x
    PathBound p e j (forceLip p l b C) D τ p.h
      ((1/2:ℝ)^m * (‖y-w‖/otherWeight D j)) (T^[m] y - T^[m] w) := by
  intro T
  have hp := g.weight_other.1
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact g.path_all hτ le_rfl _
  | succ m ih =>
    have hu := h.map_bound he g hτ hz (i := p.h) ⟨by linarith [h.order],le_rfl⟩
      (by positivity) ih n x x
    rw [sub_self x,mul_zero,abs_zero,add_zero] at hu
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      show (1/2:ℝ)^(m+1) * (‖y-w‖/otherWeight D j) =
        ((1/2:ℝ)^m * (‖y-w‖/otherWeight D j))/2 by ring]
    exact hu

theorem CutDomain.fixed_mixed (n : ℕ) (x : ℝ) :
    ∃! y, mixMap g.span n τ j Z x y = y := by
  let T := mixMap g.span n τ j Z x
  have hm := geometric_zero.const_mul (4*H/otherWeight D j)
  rw [mul_zero] at hm
  obtain ⟨m,hm'⟩ := (hm.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  have hc : ContractingWith (1/2) (T^[m]) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun y w => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    have hp := g.weight_other.1
    have hb := h.iterate_bound he g hτ hz n x y w m
    refine (g.path_norm hτ (by positivity) hb).trans ?_
    push_cast
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hm' (norm_nonneg _))
  exact ⟨_,hc.isFixedPt_fixedPoint_iterate,fun w hw =>
    hc.fixedPoint_unique (Function.IsFixedPt.iterate (f := T) (x := w) hw m)⟩

theorem CutDomain.fixed_bound (hi : i ∈ Icc (-p.h) p.h)
    (hy : mixMap g.span n τ j Z x y = y) (hw : mixMap g.span n τ j Z z w = w) :
    PathBound p e j (forceLip p l b C) D τ i (2*|(q p j)^((i-p.h)/2)*(x-z)|) (y-w) := by
  let a := ‖y-w‖ / otherWeight D j
  let d := |(q p j)^((i-p.h)/2)*(x-z)|
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) g.weight_other.1.le
  have hd : 0 ≤ d := abs_nonneg _
  have hb (m : ℕ) : PathBound p e j (forceLip p l b C) D τ i
      ((1/2:ℝ)^m * a + 2*d) (y-w) := by
    induction m with
    | zero =>
      rw [pow_zero,one_mul]
      exact fun t => (g.path_all hτ hi.2 (y-w) t).mono (le_add_of_nonneg_right (by positivity))
    | succ m ih =>
      have H' := h.map_bound he g hτ hz hi (by positivity) ih n x z
      rw [hy,hw] at H'
      rw [show (1/2:ℝ)^(m+1)*a + 2*d = ((1/2:ℝ)^m*a + 2*d)/2 + d by ring]
      exact H'
  have ht := (geometric_zero.mul_const a).add_const (2*d)
  rw [zero_mul,zero_add] at ht
  exact fun t => StepBall.limit ht (fun m => hb m t)


end FoldManifolds
