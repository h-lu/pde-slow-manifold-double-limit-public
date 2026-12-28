module
public import Solution.LiftBounds.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlling the full lifted differential at every cooled point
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

theorem restored :
    HeatBasis p n e E₀ (S.A e) (S.crit n) t (low p e v₀)
      (mainColumn p n e (S.m e n) (par t v₀)) ∧
    Beside (20*e^9) (fderiv ℝ (lift n (S.m e n).ψ) (par t v₀))
      (mainColumn p n e (S.m e n) (par t v₀)) := by
  have hj := jetDomain_mem q.force.order q.force.entry q.epos hx
  have hu := h.basis hj hn hj.1.1 hc.price hc.room (q.starter_mean hj) (q.base_time hj ht)
  refine ⟨hu,hu.close ?_ ?_⟩
  · rw [q.complete hj,add_sub_cancel_left]
    have hi := (q.tail.ambient q.cost hx (le_refl (J p e))).1 ht
    rw [mul_assoc] at hi
    exact hi.trans hc.late
  intro v
  rw [q.complete hj,add_sub_cancel_left]
  exact q.both_directions h hc hn hx ht hw v

end BandRecovery

end FoldManifolds

