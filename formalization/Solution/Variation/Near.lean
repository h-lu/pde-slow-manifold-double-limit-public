module
public import Solution.Variation.Drive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Control on the single near-resonant fast row
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem ResponseGate.pow_mono {p : Data} {e L R H D : ℝ} {j : ℕ}
    (g : ResponseGate p e j L R H D) {u : ℝ} (hu : 0 ≤ u)
    {n m : ℕ} (hn : n ≤ m) : D^n*u ≤ D^m*u :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g.one hn) hu

theorem ResponseGate.scale_area {p : Data} {e L R H D : ℝ} {j : ℕ}
    (g : ResponseGate p e j L R H D) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    timeSpan p e * (L*(D^n*u)) ≤ D^(n+2)*u := by
  have := g.pos
  refine (mul_le_mul g.span_le (mul_le_mul_of_nonneg_right g.lip_le
    (by positivity : 0 ≤ D^n*u)) (mul_nonneg g.lip (by positivity)) g.pos.le).trans_eq ?_
  ring

variable {p : Data} {e τ t L R H D A B M N b x : ℝ} {j k : ℕ} {F X₀ : Path}
variable {af as₀ : ℝ → ℝ}

namespace Drive

variable (h : Drive p e j L R D τ x M N b F X₀ af as₀)
  (g : ResponseGate p e j L R H D) (hA : 0 ≤ A)
  (hx : ∀ t ∈ stepInterval p e, ‖X₀ t‖ ≤ A)
include h g hA hx

theorem forcing_near (ht : t ∈ stepInterval p e) (hk : CloseFast p e j k) :
    |(F t).fst k| ≤ L*|(X₀ t).fst k| +
      (af t + (L*(2*(D^3*spread p j A M b))+R*spread p j A M b)) := by
  have h₁ : ‖selectRows (CloseFast p e j) (X₀ t).fst‖ ≤ |(X₀ t).fst k| := by
    apply selectRows_subsingleton (fun _ _ hu hv => CloseFast.unique g.length g.parameter g.row hu hv)
      (abs_nonneg _)
    intro m hm
    rw [hm.unique g.length g.parameter g.row hk]
  have h₂ := h.far g hA hx ht
  have h₃ := (norm_without_selected p e j (X₀ t)).trans (add_le_add
    (add_le_add h₁ h₂.1) h₂.2)
  have h₄ : rowDecay p j*‖selectedSlow j (X₀ t)‖ ≤ spread p j A M b := by
    rw [norm_selected]
    exact (mul_le_mul_of_nonneg_left ((coord_le _ _).trans
        ((WithLp.norm_snd_le _ _).trans ((hx t ht).trans (le_add_of_nonneg_right h.nonneg))))
      (rowDecay_pos p g.row).le).trans (le_add_of_nonneg_right h.external)
  linarith only [h.fast t ht k hk,mul_le_mul_of_nonneg_left h₃ g.lip,
    mul_le_mul_of_nonneg_left h₄ g.remote]

omit hx in
theorem area_near :
    Area (past p e) (last p e) (D^6*spread p j A M b)
      (fun t => af t + (L*(2*(D^3*spread p j A M b))+R*spread p j A M b)) := by
  have hS := h.spread_nn hA
  have hD := g.pos
  have hL := g.lip
  have hR := g.remote
  have hC := h.fast_cost.add (Area.constant
    (by positivity : 0 ≤ L*(2*(D^3*spread p j A M b))+R*spread p j A M b) _ _) g.span
  apply hC.mono
  have h₁ : D*(rowDecay p j*M+b) ≤ D^5*spread p j A M b :=
    (mul_le_mul_of_nonneg_left (spread_le (p := p) hA) hD.le).trans
      (by simpa only [pow_one] using g.pow_mono hS (by decide : 1 ≤ 5))
  have h₂ : timeSpan p e * (R*spread p j A M b) ≤ D^5*spread p j A M b := by
    have h₀ := mul_le_mul g.span_le (mul_le_mul_of_nonneg_right g.remote_le hS)
      (mul_nonneg hR hS) hD.le
    exact h₀.trans ((show D*(D*spread p j A M b) = D^2*spread p j A M b by ring).le.trans
      (g.pow_mono hS (by decide)))
  have h₃ : timeSpan p e * (L * (D^3*spread p j A M b)) ≤ D^5*spread p j A M b :=
    g.scale_area hS 3
  apply le_trans _ (g.pow_budget (by norm_num : (4:ℝ) ≤ 16) hS 5)
  unfold timeSpan at h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem near (ht : t ∈ stepInterval p e) :
    ‖selectRows (CloseFast p e j) (X₀ t).fst‖ ≤ D^8*spread p j A M b := by
  have hS := h.spread_nn hA
  have hD := g.pos
  apply selectRows_subsingleton (fun _ _ hu hv => CloseFast.unique g.length g.parameter g.row hu hv)
    (by positivity)
  intro k hk
  have he := edge_mem g.span (fastGap p e j k)
  have hv : ContinuousOn (fun r => (X₀ r).fst k) (stepInterval p e) :=
    ((fastRow k).continuous.comp h.continuous).continuousOn
  have hr (r) (hr : r ∈ stepInterval p e) : (X₀ r).fst k =
      FoldManifolds.response (fastGap p e j k) (edgeFast p e j k) 0 (fun s => (F s).fst k) r := by
    rw [h.response]; exact linearMixed_fast _ _ _ _ _ hr h.cont _
  have hc := response_control he (fun _ hr => edge_direction hr _) g.rate.le g.lip
    (by unfold stepRate; linarith [g.lip]) (by positivity) (h.area_near g hA)
    hv hr (fun _ hs => h.forcing_near g hA hx hs hk) ht
  rw [abs_zero,zero_add] at hc
  refine (hc.trans (mul_le_mul_of_nonneg_left
    ((expDistance_bound g.rate.le he ht).trans g.fast) (by positivity))).trans ?_
  exact (show 2*(D^6*spread p j A M b)*D = 2*(D^7*spread p j A M b) by ring).le.trans
    (g.pow_budget (by norm_num) hS 7)

theorem rest (ht : t ∈ stepInterval p e) :
    ‖X₀ t - selectedSlow j (X₀ t)‖ ≤ D^9*spread p j A M b := by
  have hs := h.spread_nn hA
  have hd := h.far g hA hx ht
  apply le_trans _ (g.pow_budget (by norm_num : (3:ℝ) ≤ 16) hs 8)
  linarith only [norm_without_selected p e j (X₀ t),hd.1,hd.2,h.near g hA hx ht,
    g.pow_mono hs (by decide : 3 ≤ 8)]

end Drive

end FoldManifolds
