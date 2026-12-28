module
public import Solution.Mixed.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mapping the three bounds through a Lipschitz source with one distant row
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def StepSource (p : Data) (e : ℝ) (j : ℕ) (L R : ℝ) (x w : E) : Prop :=
  ‖w‖ ≤ L * ‖x‖ ∧ ‖w.snd‖ ≤ e * (L * ‖x‖) ∧
    ∀ k, CloseFast p e j k →
      |w.fst k| ≤ L*‖x - selectedSlow j x‖ + R*rowDecay p j*‖selectedSlow j x‖

variable {p : Data} {j : ℕ} {e L R H D τ t A : ℝ} {x w : E}

namespace StepSource
variable (g : StepGate p e j L R H D) (hA : 0 ≤ A) (hτ : τ ∈ stepInterval p e)
  (ht : t ∈ stepInterval p e) (hx : StepBall p e j L D τ t A x) (h : StepSource p e j L R x w)
include g hA hτ ht hx h

theorem distinguished :
    |w.snd j| ≤ stepRate L * e * (A/2) * expDistance (stepRate L*e) τ t := by
  have hl := g.lip
  have he := g.ep
  have hs : 0 ≤ slowWeight e L τ t := (expDistance_pos _ _ _).le
  refine (coord_le _ _).trans (h.2.1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hx.norm g hA hτ ht) hl) he.le).trans ?_))
  change _ ≤ stepRate L * e * (A/2) * slowWeight e L τ t
  unfold stepRate
  linarith [show 0 ≤ e * A * slowWeight e L τ t by positivity,
    show 0 ≤ e * L * A * slowWeight e L τ t by positivity]

theorem exceptional {k : ℕ} (hk : CloseFast p e j k) :
    |w.fst k| ≤ stepRate L * (A/2*(D^4 * rowDecay p j)) *
      expDistance (stepRate L) (edgeFast p e j k) t := by
  have hu := h.2.2 k hk
  rw [norm_selected] at hu
  have h₀ := g.lip
  have hs := (hx.1.trans (mul_le_mul_of_nonneg_left (g.weight_slow hτ ht).2 hA))
  have hr : R * rowDecay p j * |x.snd j| ≤ A * fastWeight p e j L D k t := by
    refine (mul_le_mul_of_nonneg_left hs (mul_nonneg g.remote (rowDecay_pos _ g.row).le)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (g.expected_remote ht k) hA
  refine (hu.trans (add_le_add (mul_le_mul_of_nonneg_left (hx.offrow g hA ht hk) h₀) hr)).trans ?_
  have hf := g.weight_other.1.le.trans (g.other_fast ht k)
  have h₁ := mul_nonneg hA hf
  have h₂ := mul_nonneg h₀ h₁
  simp only [fastWeight,stepRate] at h₁ h₂ ⊢
  linarith

theorem total : ‖w‖ ≤ L*(4*A*H) :=
  h.1.trans (mul_le_mul_of_nonneg_left (hx.uniform g hA hτ ht) g.lip)

end StepSource

theorem StepGate.far_cost (g : StepGate p e j L R H D) (hA : 0 ≤ A) :
    2 * (L * (4*A*H) / bandWidth p e j) ≤ A/2 * otherWeight D j := by
  have hD := g.pos
  have hH := zero_le_one.trans g.H_one
  have hL := g.lip
  have hi : 0 ≤ (μ p 1*e/4)⁻¹ :=
    inv_nonneg.mpr (div_nonneg (mul_nonneg (μ_nonneg _ _) g.ep.le) (by norm_num))
  have hc : 16 * L * H * (μ p 1*e/4)⁻¹ ≤ D^4 :=
    (mul_le_mul (mul_le_mul (mul_le_mul g.large g.lip_le hL hD.le)
      g.uniform hH (by positivity)) g.inv hi (by positivity)).trans_eq (by ring)
  rw [bandWidth,div_eq_mul_inv,mul_inv,otherWeight]
  linarith [mul_le_mul_of_nonneg_right hc
    (show 0 ≤ A*(j:ℝ)⁻¹ by positivity)]


end FoldManifolds
