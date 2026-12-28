module
public import Solution.Elliptic.Flux
public import Solution.Prefix.Rows
public import Solution.Mixed.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High slow labels have a small effect on the fast entrance field
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

theorem recover_one_order (p : Data) (h : ∀ j, μ p j * u j = v j) :
    ‖u‖ ≤ ‖lower p (p.h-1) u‖ + ‖lower p (p.h-1) v‖ := by
  have hs : p.h-1 ≤ p.h := by linarith
  refine le_trans ?_ (norm_add_le _ _)
  rw [← lower_add _ hs]
  apply norm_le_of_coords
  intro j
  rw [lower_coord p hs,lp.coeFn_add,Pi.add_apply,← h,← one_add_mul,← mul_assoc]
  have hq : 1 ≤ (q p j)^((p.h-1-p.h)/2) * (1+μ p j) := by
    change 1 ≤ _ * q p j
    rw [← Real.rpow_add_one (q_pos p j).ne']
    exact Real.one_le_rpow (one_le_q p j) (by linarith)
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hq)]
  exact le_mul_of_one_le_left (abs_nonneg _) hq

theorem J_inv_small (hB : 1 ≤ p.B) (a : ℕ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (J p e:ℝ)⁻¹ ≤ e^a := by
  filter_upwards [absorb_inverse_power 1 a hB,self_mem_nhdsWithin] with e h₁ he
  have h₂ := h₁.trans (J_lower p e)
  have he' : 0 < e := he
  rw [one_mul,Real.rpow_neg he'.le,Real.rpow_natCast] at h₂
  exact inv_le_of_inv_le₀ (by positivity) h₂

namespace RootDomain
variable (h : RootDomain p δ)
include h

theorem high_loss (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (e : ℝ) :
    ‖baseLift p n k w - baseLift p n k (low p e w)‖ ≤
      (rootLip p + rootFluxLip p) * lengthFactor p * ‖w‖ * (J p e:ℝ)⁻¹ := by
  have hs : p.h-1 ∈ Icc (-p.h) p.h := ⟨by linarith [h.order], by linarith⟩
  have hw' : ‖low p e w‖ < 2*p.r := (norm_clip_le _ _).trans_lt hw
  have hb := recover_one_order (u := baseLift p n k w - baseLift p n k (low p e w))
    (v := baseFlux p n k w - baseFlux p n k (low p e w)) p (fun j => by
      simp only [lp.coeFn_sub,Pi.sub_apply,mul_sub,hg.flux hw j,hg.flux hw' j])
  have hi := hb.trans (add_le_add (h.lift_lip hg hw hw' hs) (h.flux_lip hg hw hw' hs))
  rw [← add_mul,← high,high_eq] at hi
  have hj := weight_to_power h.length hs (J_pos p e)
  rw [show p.h-1-p.h = -1 by ring,Real.rpow_neg_one] at hj
  have hu := (lower_tail_estimate p hs.2 (ext w) (J p e))
  rw [show p.h-1-p.h = -1 by ring,norm_ext] at hu
  refine (hi.trans (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _)))
    (by linarith [h.lip,h.flux_pos]))).trans_eq ?_
  ring

end RootDomain


end FoldManifolds

