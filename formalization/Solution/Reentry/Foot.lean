module
public import Solution.Reentry.Apply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The induced shift of the recovered PDE label and the unchanged finite input
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}

/-- An omitted physical packet whose linearized low response vanishes,
and whose free quadratic response prescribes v at the starting time. -/
structure OmittedPulse (p : Data) (n : ℕ) (e a d : ℝ) (Y : ℝ → X) (w : X) (v : W) : Prop where
  rate : 0 < d
  width : 1/d ≤ stepLength p e
  small : ‖w‖ ≤ 1
  inactive : P n w = 0
  mean : w 0 = 0
  tail : ∀ j, d ≤ slowRate p e j + -(e*M p e) ∨ w j = 0
  output : Encodes p e a w (ext v)
  linear : ∃ L, SlowLinear p pde e a 0 (last p e) (selfPotential p e Y) L ∧
    L 0 = w ∧ ∀ j < J p e, L (last p e) j = 0

theorem OmittedPulse.clip_add (h : OmittedPulse p n e a d y w c') (w₀ : W) :
    clip n (w₀+FoldManifolds.tail w) = clip n w₀ := by
  apply extLI.injective
  change ext _ = ext _
  rw [ext_clip,ext_clip,show ext (w₀+FoldManifolds.tail w) = ext w₀+ext (FoldManifolds.tail w) from extLI.map_add _ _,
    P_add,ext_tail,Q,P_one,h.mean,flat_zero,sub_zero,h.inactive,add_zero]

namespace LaunchBase
variable (h : LaunchBase p e a m₀ c)
include h

theorem lift_pulse (hW : OmittedPulse p n e a d (initialSlow m₀ c) w c')
    (hw : AtEntrance p pde m₀ (baseInput m₀ c + FoldManifolds.tail w) w₁)
    (hr : ‖baseInput m₀ c + FoldManifolds.tail w‖ ≤ p.r/4)
    (hv : low p e c' = c') (hs : fluxLoss p e a ≤ 1/28) :
    ‖low p e w₁-c-c'‖ ≤ fluxLoss p e a * (28*‖c'‖ + 56*packetCost p a d w) := by
  have hi : ext (baseInput m₀ c + FoldManifolds.tail w) = initialSlow m₀ c 0 + w := by
    rw [show ext (baseInput m₀ c + FoldManifolds.tail w) = ext (baseInput m₀ c) + ext (FoldManifolds.tail w)
      from extLI.map_add _ _,h.input,ext_tail,Q,P_one,hW.mean,flat_zero,sub_zero]
  obtain ⟨L,hL,h₁,h₂⟩ := hW.linear
  obtain ⟨x,hx⟩ := h.echo hw hr hW.rate hW.width hi hW.small hW.tail hL h₁ h₂
  have hz : (initialSlow m₀ (low p e w₁)-initialSlow m₀ c) (past p e) - ext c' =
      ext (low p e w₁-c-c') := by
    rw [Pi.sub_apply,h.start,(h.shifted hw).start]
    exact (congrArg (fun x : X => x - ext c') (extLI.map_sub (low p e w₁) c).symm).trans
      (extLI.map_sub _ _).symm
  have hp : P (J p e) (ext (low p e w₁-c-c')) = ext (low p e w₁-c-c') := by
    rw [← ext_clip,clip_sub,clip_sub,← show low p e = clip (J p e) from rfl,
      low_idem,h.fixed,hv]
  have hm := hx.displacement hW.output (by rw [hz]; exact hp) hs
  rwa [hz,norm_ext,norm_ext] at hm

end LaunchBase

end FoldManifolds
