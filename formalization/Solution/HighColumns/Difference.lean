module
public import Solution.HighColumns.Movement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous control of the time direction at two different hits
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
namespace ColumnData
variable (h : ColumnData p l K b C M δ N e A) (hg : EntranceData p n κ)
include h hg

theorem two_velocities (hg' : EntranceData p pde κ') (h₀ : MatchedLabels p n e u u')
    (hr : HighRank p (d*2) U)
    (ha : a ∈ Ioc 0 (1/4)) (ht : t ∈ Ico 1 (last p e)) (hs : s ∈ Ico 1 (last p e))
    (hΔ : |s-t| ≤ a^2)
    (hc : sameCost p l b C M N e (U e) * (1/(n:ℝ)^d+‖u-u'‖) ≤ a^3) :
    ‖rootTime p n e A κ u s-rootTime p pde e A κ' u' t‖ ≤ (2+3*lateMove p l b C δ e)*a := by
  have hu : ‖u‖ < 2*p.r := by linarith [h₀.left,h.root.radius]
  have hv : ‖u'‖ < 2*p.r := by linarith [h₀.right,h.root.radius]
  exact (h.start hg ⟨clip_low h₀.ge h₀.low,hu⟩ h₀.low).two_times
    (h.start hg' ⟨clip_pde _,hv⟩ h₀.low') h.force h.root.toRootDomain ha ht hs hΔ
    (fun _ hx => (h.same_value hg hg' h₀ hr hx).trans hc)

end ColumnData

end FoldManifolds

