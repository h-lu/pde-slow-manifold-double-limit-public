module
public import Solution.FixedRank.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on the enlarged domain and same-time comparison on the closed strip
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
variable {C₀ C₁ η ζ E₁ c U : ℝ} {κ : ℕ → Critical} {ρ : ℝ}
variable {H₀ c₀ c₁ : ℝ}

theorem same_strip_lip {G : Chart} (hx : x ∈ strip (horizon p e) (2*p.r)) (hy : y ∈ strip (horizon p e) (2*p.r))
    (ht : x.fst = y.fst) (ha : 0 ≤ a)
    (hd : ∀ z ∈ strip (horizon p e) (2*p.r), DifferentiableAt ℝ G z)
    (hb : ∀ z ∈ strip (horizon p e) (2*p.r), ∀ v : W, ‖fderiv ℝ G z (par 0 v)‖ ≤ a*‖v‖) :
    ‖G x - G y‖ ≤ a*‖x.snd - y.snd‖ := by
  let F := fun v : W => par x.fst v
  have hF (v : W) : HasFDerivAt F parLabel v := by
    have he : F = fun w => par x.fst 0 + parLabel w := by
      ext1 w; simp [F,par_add]
    rw [he]
    exact parLabel.hasFDerivAt.const_add _
  have hz (z : W) (h : z ∈ ball 0 (2*p.r)) : F z ∈ strip (horizon p e) (2*p.r) :=
    ⟨hx.1,by change ‖z‖ < _; simpa using h⟩
  have hh := (convex_ball (0:W) (2*p.r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := G ∘ F) (f' := fun v => (fderiv ℝ G (F v)).comp parLabel)
    (fun z h => ((hd _ (hz z h)).hasFDerivAt.comp z (hF z)).hasFDerivWithinAt)
    (fun z h => ContinuousLinearMap.opNorm_le_bound _ ha (hb _ (hz z h)))
    (x := y.snd) (y := x.snd) (by simpa using hy.2) (by simpa using hx.2)
  rw [Function.comp_apply,Function.comp_apply,show F y.snd = y from par_ext ht rfl] at hh
  exact hh

namespace BandPlan
variable (q : BandPlan p l n K b C M e H N E₀ S)
include q

theorem tail_lip (hm : J p e ≤ m) (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e) :
    ‖remainder p n e (S.m e n) m x - remainder p n e (S.m e n) m y‖ ≤
      bandTail p l b C M H N E₀ * (allTimeCost p l b C e+1) * logLoss p m * ‖x-y‖ := by
  apply (jetDomain_convex p e).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (q.remainder_smooth hz m).differentiableAt one_ne_zero) _ hy hx
  intro z hz
  have hp := q.price_nn
  have hL := zero_le_one.trans (q.all_time hz).one
  have hm' := logLoss_pos p ((J_pos p e).trans_le hm)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hd := q.remainder_derivative hz q.hh (q.all_time hz) hm u
  rw [obs_self] at hd
  exact hd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (directionNorm_le le_rfl hL u) hp) hm'.le).trans_eq (by ring))

end BandPlan

def bandLiftCost (p : Data) (l : ℕ) (b C M e H N E₀ : ℝ) :=
  E₀*(2+(J p e:ℝ)^2) +
    bandTail p l b C M H N E₀ * (allTimeCost p l b C e+1) * logLoss p (J p e) + e + 2

namespace BandPlan
variable (q : BandPlan p l n K b C M e H N E₀ S)
include q

theorem lift_cost_pos (hx : x ∈ jetDomain p e) : 0 < bandLiftCost p l b C M e H N E₀ := by
  have h1 := zero_le_one.trans (q.all_time hx).one
  have h2 := logLoss_pos p (J_pos p e)
  have h3 := q.price_nn
  have h4 := q.cost
  have he := q.chain.parameter.1
  unfold bandLiftCost
  positivity

theorem lift_lip (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e) :
    ‖lift n (S.m e n).ψ x - lift n (S.m e n).ψ y‖ ≤ bandLiftCost p l b C M e H N E₀ * ‖x-y‖ := by
  rw [q.wide.lift_start hx.1,q.wide.lift_start hy.1, add_sub_add_comm,
    add_sub_add_comm,add_sub_add_comm,bandLiftCost,add_mul,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (active_correction_lip p n e x y))
  refine (norm_add_le _ _).trans (add_le_add ?_ (meanPath_lip p q.chain.parameter.1.le x y))
  exact (norm_add_le _ _).trans (add_le_add (q.base.lip q.cost q.force.order hx hy)
    (q.tail_lip le_rfl hx hy))

end BandPlan

def bandInverseCost (p : Data) (l : ℕ) (b C M e H N E₀ : ℝ) :=
  e⁻¹ + labelCost p l b C e E₀ * (1 + bandLiftCost p l b C M e H N E₀ * e⁻¹)

def bandChartCost (p : Data) (l : ℕ) (b C M e H N E₀ : ℝ) :=
  max 1 (max (bandLiftCost p l b C M e H N E₀) (bandInverseCost p l b C M e H N E₀))

theorem bandChartCost_pos (p : Data) (l : ℕ) (b C M e H N E₀ : ℝ) :
    0 < bandChartCost p l b C M e H N E₀ := zero_lt_one.trans_le (le_max_left _ _)


end FoldManifolds

