module
public import Solution.HighColumns.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Control of both velocities at their respective observation times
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

theorem LateVariation.before (hv : LateVariation p e D₀ Y) (ha : a ∈ Ioc 0 (1/4))
    (ht : 1 ≤ t) (ht' : t ≤ last p e) (hs : s ∈ Icc (t-a^2) t) :
    ‖Y s-Y t‖ ≤ D₀*a := by
  apply hv a ha t s
  · rw [min_eq_right hs.2]
    nlinarith [ha.1,ha.2,hs.1]
  · rwa [max_eq_left hs.2]
  rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
  linarith [hs.1]

theorem LowStart.two_times (h : LowStart p n e A κ u Y) (h' : LowStart p m e A κ' u' Z)
    (g : ForceJets p l K b C M) (hd : RootDomain p δ)
    (ha : a ∈ Ioc 0 (1/4)) (ht : t ∈ Ico 1 (last p e)) (hs : s ∈ Ico 1 (last p e))
    (hΔ : |s-t| ≤ a^2) (hr : ∀ r ∈ stepInterval p e, ‖Y r-Z r‖ ≤ a^3) :
    ‖deriv Y s-deriv Z t‖ ≤ (2+3*lateMove p l b C δ e)*a := by
  obtain ⟨F,hf,hv⟩ := h.velocity g hd
  obtain ⟨G,hg,hw⟩ := h'.velocity g hd
  have hp := (past_bounds p g.order e).2
  have hi := velocity_from_fields ha.1 (show past p e ≤ t-a^2 by
    nlinarith [ht.1,ha.1,ha.2]) ht.2.le hf hg
    (fun _ hx => hv.before ha ht.1 ht.2.le hx)
    (fun _ hx => hw.before ha ht.1 ht.2.le hx) hr
  have hx := hv a ha t s (le_min (by linarith [ht.1]) (by linarith [hs.1]))
    (max_le ht.2.le hs.2.le) hΔ
  rw [(hf.derive s ⟨by linarith [hs.1],hs.2⟩).deriv,
    (hg.derive t ⟨by linarith [ht.1],ht.2⟩).deriv]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F t) _).trans
    ((add_le_add hx hi).trans_eq (by ring))

end FoldManifolds

