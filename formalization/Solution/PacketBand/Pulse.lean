module
public import Solution.PacketBand.Mix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of a compensated physical input supported wholly beyond n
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
variable {i₀ j₀ k₀ k₁ r₀ r₁ l₀ : ℕ} {X₀ X₁ X₂ : X} {a₀ b₀ c₀ a₁ b₁ : ℝ}
variable {H₀ : ℕ} {I I' : Fin (H₀+1)} {J₀ J₁ : Fin H₀}

theorem BandReady.pulse (h : BandReady p n e a) (g : LaunchBase p e a m₀ c)
    (hv : pulseEnergy p n e a (ext c') ≤ 1) :
    ∃ w, OmittedPulse p n e a (packetRate e n) (initialSlow m₀ c) w c' ∧
      ‖w‖^2 ≤ pulseEnergy p n e a (ext c') ∧
      packetCost p a (packetRate e n) w ≤ weakPrice p e * ‖c'‖ := by
  obtain ⟨b,hb,hl⟩ := g.null_copies n (ext c')
  have hi := h.inactive (ext c') b
  have hs := h.energy (ext c') hb
  refine ⟨_,⟨h.rate,h.span,?_,hi,input_tail a _ _ h.finite,?_,
    h.encoded (ext_zero_apply _) hb,hl⟩,hs,?_⟩
  · nlinarith only [hs.trans hv]
  · intro j
    rcases lt_or_ge j n with hj|hj
    · exact Or.inr (input_tail a _ _ hj)
    exact Or.inl (h.gap hj)
  simpa only [norm_ext] using h.weak hi hs

end FoldManifolds

