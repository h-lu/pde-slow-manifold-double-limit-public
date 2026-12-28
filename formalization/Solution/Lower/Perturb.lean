module
public import Solution.Lower.Coercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative finite-plane error at the selected input
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}

variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}

theorem clip_nested (hn : 0 < n) (hn' : n ≤ j) (hw : clip n w = w) : clip j w = w := by
  apply extLI.injective
  rw [extLI_apply,extLI_apply,ext_clip]
  refine eq_of_coords fun m => ?_
  rw [P_apply]
  split
  · rfl
  next hm =>
    have hh : ¬keeps n m := not_or.mpr ⟨hn.ne',fun hx => hm (Or.inr (hx.trans_le hn'))⟩
    rw [← hw,ext_clip,P_apply,ite_eq_right hh]

theorem transfer_gain (ha' : d ≤ η*a) (hh : 0 ≤ η) (hu : 0 ≤ U)
    (hb : 0 ≤ b)
    (hw : r ≤ U^4*d) (hy : a*b ≤ 2*U*c) :
    U*r*b ≤ 2*U^6*η*c := by
  have hi := hw.trans (mul_le_mul_of_nonneg_left ha' (by positivity))
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hu) hb
  linarith only [hx,mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ U^5*η)]

theorem finite_relative (hh : 4 ≤ U) (he : 0 ≤ η) (hs : U^8*η ≤ 1)
    (hx : ‖x-y‖ ≤ 2*U^6*η*‖y‖) : ‖x-y‖ ≤ 4*U^6*η*‖x‖ := by
  have hu : 0 < U := by linarith
  have h : 4*U^6*η ≤ 1 := (le_trans (by
    linarith only [mul_le_mul_of_nonneg_right (by nlinarith : 4 ≤ U^2)
      (by positivity : 0 ≤ U^6*η)]) hs)
  have hy : ‖y‖ ≤ 2*‖x‖ := by
    have ht := norm_le_norm_sub_add y x
    rw [norm_sub_rev] at ht
    linarith only [ht,hx,mul_le_mul_of_nonneg_right h (norm_nonneg y)]
  linarith only [hx,mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ U^6*η)]

theorem nearby_row (hh : 4 ≤ U) (he : 0 ≤ η)
    (hx : ‖x-y‖ ≤ 4*U^6*η*‖x‖) (hr : |r| ≤ U^2) (hy : y.fst m = r*y.snd m) :
    |x.fst m-r*x.snd m| ≤ U^10*η*‖x‖ := by
  have h₁ : |x.fst m-y.fst m| ≤ ‖x-y‖ := by
    simpa only [fast_sub,lp.coeFn_sub,Pi.sub_apply] using
      (coord_le (x-y).fst m).trans (WithLp.norm_fst_le _ (x-y))
  have h₂ : |x.snd m-y.snd m| ≤ ‖x-y‖ := by
    simpa only [slow_sub,lp.coeFn_sub,Pi.sub_apply] using
      (coord_le (x-y).snd m).trans (WithLp.norm_snd_le _ (x-y))
  rw [show x.fst m-r*x.snd m = (x.fst m-y.fst m)-r*(x.snd m-y.snd m) by rw [hy]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h₃ := mul_le_mul hr (h₂.trans hx) (abs_nonneg _) (sq_nonneg _)
  have hu : 0 < U := by linarith
  have ht : 4*(1+U^2) ≤ U^4 := by nlinarith [show 16 ≤ U^2 by nlinarith]
  linarith only [h₁,hx,h₃,mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ U^6*η*‖x‖)]

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

variable (h : TurnBudget p l b C M N D₀ H L B e j U)
include h

theorem finite_error (hd : RootStability p δ N) (ht : t ∈ Ioo τ T) (hn : n ∈ Ioc 0 j)
    (hw : w ∈ ballN n (2*p.r)) (hp : FreePlane p n e τ (A τ) k w t P) (v : D) :
    ‖P v-flatLift p n e τ A k t v‖ ≤ U*‖w‖*(|v.fst|+‖v.snd‖) := by
  have he : clip (j+1) w = w := clip_nested hn.1 (hn.2.trans (Nat.le_succ j)) hw.1
  have hv := (g.time_shift hd hw.2 (Nat.succ_pos _) he ht).trans
    (mul_le_mul_of_nonneg_right h.time (norm_nonneg _))
  have hx := hd.free_change g.toForceJets g.toLaunchTime g.data (A τ) hw.2 g.zero_ball v.snd
    (g.span (Ioo_subset_Icc_self ht))
  rw [sub_zero] at hx
  rw [hp.full,flatLift,add_sub_add_comm,add_sub_add_right_eq_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,mul_add,mul_comm _ |v.fst|]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    (hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.change
      (norm_nonneg _)) (norm_nonneg _)))

end WaveLaunch

namespace TurnSample
variable (g : TurnSample p l b C M N D₀ H L B e σ j U η ε τ u)
include g

theorem finite_normal (w₀ : WaveLaunch p n l K b C M e τ T δ A k)
    (hd : RootStability p δ N) (ht : t ∈ Ioo τ T) (hn : n ∈ Ioc 0 j)
    (hw : w ∈ ballN n (2*p.r)) (hp : FreePlane p n e τ (A τ) k w t P)
    (hx : ‖w‖ ≤ U^4*turnSize p e τ u j) (hs : |t-u| ≤ U^8*turnSize p e τ u j) (m : ℕ) :
    NormalRow P m ε := by
  refine ⟨lowRatio p n e τ A k t m,fun v => ?_⟩
  have hu := g.budget.pos
  have hf := w₀.flat_control g.budget (Ioo_subset_Icc_self ht) hn v
  have hq := (w₀.finite_error g.budget hd ht hn hw hp v).trans (transfer_gain
    (g.visible hs) g.small_pos.le hu.le
    (by positivity) hx hf)
  have hr := finite_relative g.budget.large g.small_pos.le
    ((g.tiny (by decide : 8 ≤ 32)).le.trans g.unit_room) hq
  exact (nearby_row g.budget.large g.small_pos.le hr (w₀.ratio_size g.budget (Ioo_subset_Icc_self ht) m)
    (w₀.flat_rows (Ioo_subset_Icc_self ht) v m)).trans (mul_le_mul_of_nonneg_right
      (g.tiny (by decide)).le (norm_nonneg _))

end TurnSample

end FoldManifolds

