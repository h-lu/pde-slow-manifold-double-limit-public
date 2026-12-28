module
public import Solution.HighColumns.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform continuity over two close observation times from a preceding interval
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

theorem Evolution.recent_force (h : Evolution p n e τ L Y F) (he : 0 ≤ e)
    (ht : t ∈ Icc τ L) (hF : ∀ r ∈ Icc τ L, ‖F r‖ ≤ D₁) :
    ‖Y t-heatPair p e (t-τ) (Y τ)‖ ≤ D₁*(t-τ) := by
  conv_lhs => rw [h.integral he ht,duhamel,add_sub_cancel_left]
  rw [← abs_of_nonneg (sub_nonneg.mpr ht.1)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le ht.1]
  intro r hr
  exact (heatPair_norm _ _ _ _).trans (hF _ ⟨hr.1.le,hr.2.trans ht.2⟩)

theorem Evolution.interior (h : Evolution p n e τ L Y F) (he : 0 ≤ e)
    (ha : a ∈ Ioc 0 1) (ht : τ ≤ min t s-a) (hs : max t s ≤ L)
    (hd : |s-t| ≤ a^2) (hY : ‖Y (min t s-a)‖ ≤ D₀)
    (hF : ∀ r ∈ Icc (min t s-a) (max t s), ‖F r‖ ≤ D₁) :
    ‖Y s-Y t‖ ≤ (2*D₀+4*D₁)*a := by
  wlog hh : t ≤ s generalizing t s
  · rw [norm_sub_rev]
    rw [min_comm] at ht hY hF
    rw [max_comm] at hs hF
    rw [abs_sub_comm] at hd
    exact this ht hs hd hY hF (le_of_not_ge hh)
  rw [min_eq_left hh] at ht hY hF
  rw [max_eq_right hh] at hs hF
  rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hd
  have hi := sub_le_self t ha.1.le
  have hu := hi.trans hh
  have hz := h.restrict ht hu hs
  have h₁ := hz.recent_force he (right_mem_Icc.mpr hu) hF
  have h₂ := hz.recent_force he ⟨hi,hh⟩ hF
  have h₃ := heatPair_interior p he ha.1 (show a ≤ t-(t-a) by linarith)
    (sub_le_sub_right hh (t-a)) (by linarith) (Y (t-a))
  have hn := (norm_nonneg _).trans (hF s (right_mem_Icc.mpr hu))
  have hw : s-(t-a) ≤ 2*a := by nlinarith [ha.1,ha.2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (heatPair p e (s-(t-a)) (Y (t-a))) _).trans
    (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _
      (heatPair p e (t-(t-a)) (Y (t-a))) _).trans (add_le_add h₃ ((norm_sub_rev _ _).trans_le h₂))) |>.trans ?_)
  · linarith only [mul_le_mul_of_nonneg_left hw hn,
      mul_le_mul_of_nonneg_left hY ha.1.le,mul_nonneg hn ha.1.le]

end FoldManifolds

