module
public import Solution.Plane.Companion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform inverse of the two selected ideal columns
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

variable {U : ℝ} {P Q : Col} {α₀ : ℝ}

namespace WitnessPulse
variable (g : WitnessPulse p n l K b C M e τ T δ N D₀ H A k i j Y L B u)
include g

theorem determinant (ht : t ∈ Icc τ T) :
    let m := beat i j
    (Y t).fst m*partnerSlow p n e τ A k m t - (Y t).snd m*partnerFast p n e τ A k m t =
      transverse p n e τ A k m Y t * partnerSlow p n e τ A k m t := by
  intro m
  unfold transverse normalPart partnerFast partnerSlow
  by_cases hm : m = 0
  · simp only [hm,g.slow_zero ht,zero_mul,mul_zero,sub_zero]
  rw [ite_eq_right hm,ite_eq_right hm,g.ratio_row (Nat.pos_of_ne_zero hm) g.difference_kept ht]
  ring

variable (h : TurnBudget p l b C M N D₀ H L B e j U)
include h

theorem mixed_bound : 2*mixedCap p C D₀ H ≤ U := by
  refine le_trans (le_mul_of_one_le_right (mul_nonneg zero_le_two g.mixed_nn) ?_) h.mixed
  exact Real.one_le_exp_iff.mpr (by have := g.entry; have := g.small.1; have := g.cap.positive; positivity)

theorem ideal (ht : t ∈ Icc τ T) (hd : |t-u| ≤ spacing j*layerTime p e j) :
    let m := beat i j
    PlaneBasis ((Y t).fst m) ((Y t).snd m) (partnerFast p n e τ A k m t)
      (partnerSlow p n e τ A k m t) (U^2) := by
  intro m
  have hm : m ≤ 2 := g.near.beat_le
  have hk : keeps n m := g.difference_kept
  refine ⟨?_,(g.partner_size h hk ht).trans h.sq,?_⟩
  · refine (g.low_bound g.tests.toHighZone g.near m ht).trans
      (le_trans ?_ (h.mixed.trans h.sq))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (g.upper_time ht) (by linarith [g.cap.positive])))
        (mul_nonneg zero_le_two g.mixed_nn)
  have h₁ := (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (g.upper_time ht) g.normal_pos.le)).trans h.normal
  have h₂ := (g.lower t ht hd).trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
  have h₃ : 1 ≤ U*|transverse p n e τ A k m Y t| := by
    apply (mul_le_mul_iff_right₀ g.tests.positive).mp
    change testFloor p L B j ≤ U*testFloor p L B j*|transverse p n e τ A k m Y t| at h₂
    linarith only [h₂]
  rw [g.determinant ht,abs_mul,sq,mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le h₃ (g.partner_floor h hk hm ht)

theorem partner_change (ha : 0 ≤ a) (hw : a < 2*p.r) (ht : t ∈ Ioo τ T) :
    let m := beat i j
    ‖partnerColumn p n e τ A k m (a • modeLabel i) t -
      singlePair m (partnerFast p n e τ A k m t) (partnerSlow p n e τ A k m t)‖ ≤ U*a := by
  intro m
  have hi : ‖a • modeLabel i‖ = a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,modeLabel_norm,mul_one]
  unfold partnerColumn partnerFast partnerSlow
  split
  next hm =>
    have hc : clip (j+1) (a • modeLabel i) = a • modeLabel i := by
      change clipCL _ _ = _
      rw [map_smul,clipCL_apply,modeLabel_keep g.first (Or.inr (Nat.lt_succ_of_le g.near.below))]
    rw [hm]
    exact (g.time_shift g.stable (hi.trans_lt hw) (Nat.succ_pos _) hc ht).trans
      (by rw [hi]; exact mul_le_mul_of_nonneg_right h.time ha)
  next hm =>
    have hh := g.stable.free_change g.toForceJets g.toLaunchTime g.data (A τ) (hi.trans_lt hw)
      g.zero_ball (modeLabel m) (g.span (Ioo_subset_Icc_self ht))
    rw [sub_zero,hi,modeLabel_norm,mul_one] at hh
    rw [← g.single (Nat.pos_of_ne_zero hm) (Ioo_subset_Icc_self ht)]
    exact hh.trans (mul_le_mul_of_nonneg_right h.change ha)

end WitnessPulse

end FoldManifolds

