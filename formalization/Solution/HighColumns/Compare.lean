module
public import Solution.HighColumns.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering a velocity from field accuracy on a backward interval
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

theorem TimeCurve.backward_approx (h : TimeCurve τ L Y F) (hc : τ ≤ t-a^2)
    (ht : t ≤ L) (hv : ∀ r ∈ Icc (t-a^2) t, ‖F r - F t‖ ≤ D₀*a) :
    ‖Y t-Y (t-a^2) - a^2 • F t‖ ≤ D₀*a^3 := by
  have hi := sub_le_self t (sq_nonneg a)
  have hx := h.restrict hc ht
  have hf := (hx.speed.intervalIntegrable_of_Icc (μ := volume) hi)
  have hb : ‖∫ r in t-a^2..t, F r-F t‖ ≤ D₀*a*|t-(t-a^2)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hi]
    exact fun r hr => hv r (Ioc_subset_Icc_self hr)
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const,
    hx.ftc (right_mem_Icc.mpr hi),intervalIntegral.integral_const,
    sub_sub_cancel,abs_of_nonneg (sq_nonneg a)] at hb
  exact hb.trans_eq (by ring)

theorem velocity_from_fields (ha : 0 < a) (ht : τ ≤ t-a^2) (ht' : t ≤ L)
    (hy : TimeCurve τ L Y F) (hz : TimeCurve τ L Z G)
    (hv : ∀ r ∈ Icc (t-a^2) t, ‖F r-F t‖ ≤ D₀*a)
    (hw : ∀ r ∈ Icc (t-a^2) t, ‖G r-G t‖ ≤ D₀*a)
    (hr : ∀ r ∈ Icc τ L, ‖Y r-Z r‖ ≤ a^3) :
    ‖F t-G t‖ ≤ (2+2*D₀)*a := by
  have hi := sub_le_self t (sq_nonneg a)
  have h₁ := (hy.sub hz).backward_approx ht ht' (D₀ := 2*D₀) (fun r hm => by
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,two_mul,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hv r hm) (hw r hm)))
  rw [norm_sub_rev] at h₁
  have h₂ := (norm_le_norm_sub_add _ _).trans (add_le_add h₁
    ((norm_sub_le _ _).trans (add_le_add (hr t ⟨ht.trans hi,ht'⟩) (hr _ ⟨ht,hi.trans ht'⟩))))
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg a),Pi.sub_apply] at h₂
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos ha)).mp (h₂.trans_eq (by ring))

end FoldManifolds

