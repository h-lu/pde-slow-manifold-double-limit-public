module
public import Solution.Continuation.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slow row and absorption of the mixed response
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t L R H D A B M N b x : ℝ} {j k : ℕ} {F X₀ : Path}
variable {af as₀ : ℝ → ℝ}

namespace BandDrive

variable (h : BandDrive p e j L R D τ x M N F X₀ af as₀)
  (g : BandGate p e j L R H D) (hA : 0 ≤ A)
  (hx : ∀ t ∈ stepInterval p e, ‖X₀ t‖ ≤ A)
include h g hA hx

omit hx in
theorem area_slow :
    Area (past p e) (last p e) (N+D^27*(rowDecay p j*(A+M)))
      (fun t => as₀ t + e*L*(D^24*(rowDecay p j*(A+M)))) := by
  have hS := h.spread_nn hA
  have hD := g.pos
  have hL := g.lip
  have he := g.ep
  refine (h.slow_cost.add (Area.constant (by positivity : 0 ≤ e*L*(D^24*(rowDecay p j*(A+M))))
    _ _) g.span).mono ?_
  have h₁ : D^12*(rowDecay p j*M) ≤ D^26*(rowDecay p j*(A+M)) :=
    (mul_le_mul_of_nonneg_left (spread_le (p := p) hA) (by positivity)).trans
      (g.pow_mono hS (by decide : 12 ≤ 26))
  have h₂ : timeSpan p e * (e*L*(D^24*(rowDecay p j*(A+M)))) ≤ D^26*(rowDecay p j*(A+M)) := by
    have hs : 0 ≤ timeSpan p e := sub_nonneg.mpr g.span
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      hL (show e ≤ 1 by linarith [g.parameter.2])) (by positivity)) hs).trans (g.scale_area hS 24)
  have h₃ : 2*(D^26*(rowDecay p j*(A+M))) ≤ D^27*(rowDecay p j*(A+M)) :=
    g.pow_budget (by norm_num) hS 26
  unfold timeSpan at h₂
  linarith only [h₁,h₂,h₃]

theorem distinguished (ht : t ∈ stepInterval p e) :
    |(X₀ t).snd j| ≤ 2*H*(|x|+N)+D^29*(rowDecay p j*(A+M)) := by
  have hS := h.spread_nn hA
  have hD := g.pos
  have hN := h.slow_nn
  have he := g.ep
  have hl := g.lip
  have hv : ContinuousOn (fun r => (X₀ r).snd j) (stepInterval p e) :=
    ((slowRow j).continuous.comp h.continuous).continuousOn
  have hr (r) (hr : r ∈ stepInterval p e) : (X₀ r).snd j =
      FoldManifolds.response 0 τ x (fun s => (F s).snd j) r := by
    rw [h.response]; exact linearMixed_at _ _ _ _ _ hr h.cont
  have hf (r) (hr : r ∈ stepInterval p e) : |(F r).snd j| ≤
      e*L*|(X₀ r).snd j| + (as₀ r + e*L*(D^24*(rowDecay p j*(A+M)))) := by
    have hv := norm_le_norm_sub_add (X₀ r) (selectedSlow j (X₀ r))
    rw [norm_selected] at hv
    linarith only [h.slow r hr,mul_le_mul_of_nonneg_left
      (hv.trans (add_le_add (h.rest g hA hx hr) le_rfl)) (mul_nonneg he.le hl)]
  have hc := response_control h.time (k := 0) (fun _ _ => by rw [zero_mul])
    (mul_pos g.rate he).le (mul_nonneg he.le hl)
    (by unfold stepRate; nlinarith [mul_nonneg he.le hl]) (by positivity)
    (h.area_slow g hA) hv hr hf ht
  have h' := hc.trans (mul_le_mul_of_nonneg_left (g.weight_slow h.time ht).2 (by positivity))
  have h₂ : 2*(D^28*(rowDecay p j*(A+M))) ≤ D^29*(rowDecay p j*(A+M)) :=
    g.pow_budget (by norm_num) hS 28
  linarith only [h',h₂,mul_le_mul_of_nonneg_right g.uniform (by positivity : 0 ≤ D^27*(rowDecay p j*(A+M)))]

theorem full (ht : t ∈ stepInterval p e) :
    ‖X₀ t‖ ≤ 2*H*(|x|+N)+D^30*(rowDecay p j*(A+M)) := by
  have hS := h.spread_nn hA
  have h₂ : 2*(D^29*(rowDecay p j*(A+M))) ≤ D^30*(rowDecay p j*(A+M)) :=
    g.pow_budget (by norm_num) hS 29
  have hv := norm_le_norm_sub_add (X₀ t) (selectedSlow j (X₀ t))
  rw [norm_selected] at hv
  linarith only [hv,h.rest g hA hx ht,h.distinguished g hA hx ht,
    g.pow_mono hS (by decide : 24 ≤ 29),h₂]


omit hx in
theorem absorb (hf : A ≤ 2*H*(|x|+N)+D^30*(rowDecay p j*(A+M))) : A ≤ D^4*M := by
  have hD := g.pos
  have hM := h.nonneg
  have hn := h.slow_nn
  have h₁ := mul_le_mul g.uniform h.initial (add_nonneg (abs_nonneg _) hn) hD.le
  have h₂ := g.pow_mono hM (by decide : 0 ≤ 3)
  rw [pow_zero,one_mul] at h₂
  have h₃ : 2*(D^30*(rowDecay p j*(A+M))) ≤ A+M := by
    have hr := rowDecay_pos p g.row
    refine (g.pow_budget (by norm_num) (by positivity) 30).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      ((g.pow_mono hr.le (by decide : 31 ≤ 32)).trans g.small)
  have h₄ : 5*(D^3*M) ≤ D^4*M := g.pow_budget (by norm_num) hM 3
  linarith only [hf,h₁,h₂,h₃,h₄]

omit hx hA in
theorem uniform (ht : t ∈ stepInterval p e) : ‖X₀ t‖ ≤ D^4 * M := by
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨τ,h.time⟩ h.continuous.norm.continuousOn
  have hu (r) (hr : r ∈ stepInterval p e) : ‖X₀ r‖ ≤ ‖X₀ s‖ := hm hr
  exact (hu _ ht).trans (h.absorb g (norm_nonneg _) (h.full g (norm_nonneg _) hu hs))

end BandDrive

end FoldManifolds

