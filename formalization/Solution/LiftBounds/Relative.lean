module
public import Solution.LiftBounds.Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative cost of the remainder after the split into low and high directions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}
namespace BandRecovery
variable (q : BandRecovery p l n K b C M e H O E₀ δ S)
  (h : AtRoot p l n K b C M D₀ N e R (S.A e) (S.crit n) (S.m e n))
  (hc : DampedBudget p l b C e E₀ O R)
  (hn : Subrank (J p e) n) (hx : par t v₀ ∈ strip (horizon p e) (2*p.r))
  (ht : 1 ≤ t) (hw : Cooled p n e (par t v₀))
include q h hc hn hx ht hw

theorem both_directions (v : W) :
    E₀ * ‖fderiv ℝ (remainder p n e (S.m e n) (J p e)) (par t v₀) (par 0 v)‖ ≤
      e^10*widthSum p n e (S.A e) (S.crit n) t (low p e v₀) v := by
  have hj := jetDomain_mem q.force.order q.force.entry q.epos hx
  have hi := hw.compensate q.force.toCutDomain
    ⟨q.epos,q.chain.initial.parameter.2.trans (by norm_num)⟩ ht hc.high
  have ha := q.relative hc.cut hj hc.gap hi (activeLow_high _ _ _ v)
  dsimp only at ha
  rw [h.label (t := t) (w₀ := v₀) (wide_step hj.1) hx.2 (activeLow_twice p n e v),
    hn.active,hn.active] at ha
  have hb := ((q.tail.ambient q.cost hx (le_refl (J p e))).2 p.h
    ⟨by linarith [q.force.order],le_rfl⟩).2 (v-low p e v)
  rw [obs_self,lower_self,norm_ext,mul_assoc E₀] at hb
  let T := fderiv ℝ (remainder p n e (S.m e n) (J p e)) (par t v₀)
  have hv : T (par 0 v) = T (par 0 (low p e v)) + T (par 0 (v-low p e v)) := by
    rw [← map_add,par_add,zero_add,add_sub_cancel]
  change E₀*‖T (par 0 v)‖ ≤ _
  rw [hv,widthSum,mul_add (e^10)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) q.cost).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left ha q.cost).trans (by
    rw [← mul_assoc E₀]; exact mul_le_mul_of_nonneg_right hc.low (norm_nonneg _)))
    ((mul_le_mul_of_nonneg_left hb q.cost).trans (by
    rw [← mul_assoc E₀]; exact mul_le_mul_of_nonneg_right hc.tail (norm_nonneg _)))

end BandRecovery

end FoldManifolds

