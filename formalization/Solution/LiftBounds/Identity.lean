module
public import Solution.LiftBounds.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full derivative identity including directions outside both cutoffs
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
variable (q : BandRecovery p l n K b C M e H O E₀ δ S) (hx : y₀ ∈ jetDomain p e)
include q hx

theorem complete (u : D) :
    fderiv ℝ (lift n (S.m e n).ψ) y₀ u = mainColumn p n e (S.m e n) y₀ u +
      fderiv ℝ (remainder p n e (S.m e n) (J p e)) y₀ u := by
  let f := S.m e n
  let A := slowAxis ∘L (labelCL - activeLow p n e ∘L labelCL)
  have hc : HasFDerivAt (fun y : D => meanPath p e y.fst)
      (timeCL.smulRight (pt 0 (flat (-e)))) y₀ :=
    (meanPath_derive p e y₀.fst).hasFDerivAt.comp y₀ timeCL.hasFDerivAt
  have hd := ((((q.starter_diff hx).hasFDerivAt.add
    ((q.remainder_smooth hx (J p e)).differentiableAt one_ne_zero).hasFDerivAt).add hc).add
      A.hasFDerivAt)
  have he : lift n f.ψ =ᶠ[𝓝 y₀] (fun y => starterMap p n e f y +
      remainder p n e f (J p e) y + meanPath p e y.fst + A y) :=
    ((wide_open p e).eventually_mem hx.1).mono fun y hy => q.wide.lift_start hy
  rw [(hd.congr_of_eventuallyEq he).fderiv,add_apply,add_apply,add_apply,
    mainColumn_apply,baseColumn_apply]
  rw [add_right_comm _ _ ((timeCL.smulRight (pt 0 (flat (-e)))) u),add_right_comm _ _ (A u)]
  rfl

end BandRecovery

structure DampedBudget (p : Data) (l : ℕ) (b C e E₀ O R : ℝ) : Prop where
  cut : StartingCut p e (forceLip p l b C) R
  gap : ∀ j ≥ J p e, barrierRate p (forceLip p l b C) ≤ bandWidth p e j
  room : 1+4*forceLip p l b C ≤ slowRate p e (J p e)-rootRate p e (forceLip p l b C)
  high : ∀ j ≥ J p e, barrierExponent p (forceLip p l b C)/e ≤ slowRate p e j/2
  price : 1 ≤ E₀
  low : E₀ * (2*rowSumCost p*O^36 * logLoss p (J p e)) ≤ e^10
  tail : E₀ * (E₀ * logLoss p (J p e)) ≤ e^10
  late : E₀ * logLoss p (J p e) ≤ e^10

end FoldManifolds
