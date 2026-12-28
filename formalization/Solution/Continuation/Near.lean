module
public import Solution.Continuation.Drive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exceptional row estimate with the specified Gronwall cost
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
theorem area_near :
    Area (past p e) (last p e) (D^17*(rowDecay p j*(A+M)))
      (fun t => af t + (L*(2*(D^14*(rowDecay p j*(A+M))))+R*(rowDecay p j*(A+M)))) := by
  have hS := h.spread_nn hA
  have hD := g.pos
  have hL := g.lip
  have hR := g.remote
  have hC := h.fast_cost.add (Area.constant
    (by positivity : 0 ≤ L*(2*(D^14*(rowDecay p j*(A+M))))+R*(rowDecay p j*(A+M))) _ _) g.span
  apply hC.mono
  have h₁ : D^12*(rowDecay p j*M) ≤ D^16*(rowDecay p j*(A+M)) :=
    (mul_le_mul_of_nonneg_left (spread_le (p := p) hA) (by positivity)).trans
      (g.pow_mono hS (by decide : 12 ≤ 16))
  have h₂ : timeSpan p e * (R*(rowDecay p j*(A+M))) ≤ D^16*(rowDecay p j*(A+M)) := by
    have h₀ := mul_le_mul g.span_le (mul_le_mul_of_nonneg_right g.remote_le hS)
      (mul_nonneg hR hS) hD.le
    exact h₀.trans ((show D*(D*(rowDecay p j*(A+M))) = D^2*(rowDecay p j*(A+M)) by ring).le.trans
      (g.pow_mono hS (by decide)))
  have h₃ : timeSpan p e * (L * (D^14*(rowDecay p j*(A+M)))) ≤ D^16*(rowDecay p j*(A+M)) :=
    g.scale_area hS 14
  apply le_trans _ (g.pow_budget (by norm_num : (4:ℝ) ≤ 16) hS 16)
  unfold timeSpan at h₂ h₃
  linarith only [h₁,h₂,h₃]


theorem near (ht : t ∈ stepInterval p e) :
    ‖selectRows (CloseFast p e j) (X₀ t).fst‖ ≤ D^23*(rowDecay p j*(A+M)) := by
  have hS := h.spread_nn hA
  have hD := g.pos
  apply selectRows_subsingleton (fun _ _ hu hv => CloseFast.unique g.length g.parameter g.row hu hv)
    (by positivity)
  intro k hk
  obtain ⟨a,ha,hk'⟩ := h.fast k hk
  have hv : ContinuousOn (fun r => (X₀ r).fst k) (stepInterval p e) :=
    ((fastRow k).continuous.comp h.continuous).continuousOn
  have hf : ContinuousOn (fun r => (F r).fst k) (stepInterval p e) :=
    ((fastRow k).continuous.comp h.cont).continuousOn
  have hr (r) (hr : r ∈ stepInterval p e) : (X₀ r).fst k =
      FoldManifolds.response (fastGap p e j k) (edgeFast p e j k) 0 (fun s => (F s).fst k) r := by
    rw [h.response]; exact linearMixed_fast _ _ _ _ _ hr h.cont _
  have hc := ha.bound (t := t) (by positivity) (h.area_near g hA) hv hf hr
  rw [show (23:ℕ) = 6+17 by decide,pow_add,mul_assoc]
  refine hc (fun r hs => (hk' _ hs).trans ?_) ht
  have h₁ := h.far g hA hx hs
  have h₂ : rowDecay p j*‖selectedSlow j (X₀ r)‖ ≤ rowDecay p j*(A+M) :=
    mul_le_mul_of_nonneg_left ((norm_selected_le j _).trans
      ((hx r hs).trans (le_add_of_nonneg_right h.nonneg))) (rowDecay_pos _ g.row).le
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁.1 h₁.2) g.lip,
    mul_le_mul_of_nonneg_left h₂ g.remote]

theorem rest (ht : t ∈ stepInterval p e) :
    ‖X₀ t - selectedSlow j (X₀ t)‖ ≤ D^24*(rowDecay p j*(A+M)) := by
  have hs := h.spread_nn hA
  have hd := h.far g hA hx ht
  apply le_trans _ (g.pow_budget (by norm_num : (3:ℝ) ≤ 16) hs 23)
  linarith only [norm_without_selected p e j (X₀ t),hd.1,hd.2,h.near g hA hx ht,
    g.pow_mono hs (by decide : 14 ≤ 23)]

end BandDrive

end FoldManifolds
