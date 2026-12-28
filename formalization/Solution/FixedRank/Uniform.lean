module
public import Solution.FixedRank.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform convergence in the ambient space at a fixed parameter
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t K b C M H N δ R : ℝ} {l n j : ℕ}
  {r : ι → ℕ} {κ : ℕ → Critical} {v w : ι → W} {z a : W} {k : Critical} {A : ℝ → ℝ}
  {S : Family}
variable {f : Frame} {F : ℕ → D → Path} {x y : D} {u X₀ : ι → D} {T : ℕ → ℕ → D → Path}
variable {D₀ : ℝ}

namespace BandPlan
variable (q : BandPlan p l n K b C M e H N D₀ S)
include q

theorem tail_value_norm (hx : x ∈ wideSet p e) (hj : J p e ≤ j) :
    ‖rankTail p e S j n x‖ ≤ N^6*sumLoss p * (j:ℝ)^(-deltaH p) * (2*p.r) := by
  have hb := q.remainder_value hx hj q.hh
  rw [obs_self,sub_self,zero_sub] at hb
  have hp := sumLoss_pos q.force.order
  exact hb.trans (mul_le_mul_of_nonneg_left ((activeHigh_norm _ _ _ _).trans hx.2.le)
    (by positivity))

theorem tail_diff_norm (hx : x ∈ jetDomain p e) (hj : J p e ≤ j) :
    ‖fderiv ℝ (rankTail p e S j n) x‖ ≤
      bandTail p l b C M H N D₀ * (allTimeCost p l b C e+1) * logLoss p j := by
  have hp := q.price_nn
  have hL := zero_le_one.trans (q.all_time hx).one
  have hm := logLoss_pos p ((J_pos p e).trans_le hj)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hd := q.remainder_derivative hx q.hh (q.all_time hx) hj u
  rw [obs_self] at hd
  exact hd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (directionNorm_le le_rfl hL u) hp) hm.le).trans_eq (by ring))

end BandPlan

namespace BandRank
variable (q : BandRank p l K b C M e H N δ R S T)
  (h : ∀ n, BandPlan p l n K b C M e H N D₀ S)
include q h

theorem derivative_difference (hj : J p e ≤ j) (hn : j ≤ n) (hx : x ∈ jetDomain p e) :
    fderiv ℝ (lifted S e pde) x - fderiv ℝ (lifted S e n) x =
      (fderiv ℝ (prefixMap p e S j pde) x - fderiv ℝ (prefixMap p e S j n) x) +
      (fderiv ℝ (rankTail p e S j pde) x - fderiv ℝ (rankTail p e S j n) x) := by
  have hL (k : ℕ) := (((h k).smooth_lift hx).differentiableAt one_ne_zero).hasFDerivAt
  have hP (k : ℕ) := (((q.jets k).smooth hx.1 j).differentiableAt one_ne_zero).hasFDerivAt
  have hB (k : ℕ) := (((h k).remainder_smooth hx j).differentiableAt one_ne_zero).hasFDerivAt
  have hi := (hL pde).sub (hL n)
  refine (hi.congr_of_eventuallyEq (f₁ := (prefixMap p e S j pde-prefixMap p e S j n) +
    (rankTail p e S j pde-rankTail p e S j n)) ?_).unique
    (((hP pde).sub (hP n)).add ((hB pde).sub (hB n)))
  exact Filter.EventuallyEq.of_eq (lift_prefix_difference p S e hj hn).symm

variable {a₀ : ℝ}

theorem full_value (ha : a₀ < 2*p.r) :
    TendstoUniformlyOn (lifted S e) (lifted S e pde) atTop (strip (horizon p e) a₀) := by
  have hi := (((tendsto_rpow_neg_atTop (deltaH_pos p q.force.order)).comp
    tendsto_natCast_atTop_atTop).const_mul (N^6*sumLoss p)).mul_const (2*p.r)
  rw [mul_zero,zero_mul] at hi
  exact uniform_prefix_limit (B := rankTail p e S) hi (fun _ hj => q.uniform_value ha hj)
    (fun _ hj n _ hx => (h n).tail_value_norm (q.strip_wide ⟨hx.1,hx.2.trans ha⟩) hj)
    (fun _ hj _ hn x _ => congrFun (lift_prefix_difference p S e hj hn) x)

theorem full_derivative (ha : a₀ < 2*p.r) :
    TendstoUniformlyOn (fun n => fderiv ℝ (lifted S e n)) (fderiv ℝ (lifted S e pde))
      atTop (strip (horizon p e) a₀) := by
  have hi := (logLoss_limit q.force.order).const_mul
    (bandTail p l b C M H N D₀ * (allTimeCost p l b C e+1))
  rw [mul_zero] at hi
  have hd : strip (horizon p e) a₀ ⊆ jetDomain p e := fun _ hx =>
    jetDomain_mem q.force.order q.force.entry q.chain.parameter.1 ⟨hx.1,hx.2.trans ha⟩
  exact uniform_prefix_limit (B := fun j n => fderiv ℝ (rankTail p e S j n)) hi
    (fun _ hj => q.uniform_column ha hj)
    (fun _ hj n _ hx => (h n).tail_diff_norm (hd hx) hj)
    (fun _ hj _ hn _ hx => q.derivative_difference h hj hn (hd hx))

end BandRank


end FoldManifolds

