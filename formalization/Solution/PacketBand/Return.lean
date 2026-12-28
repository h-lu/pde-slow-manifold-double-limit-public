module
public import Solution.PacketBand.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One common physical input at all ranks through the omitted packet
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

/-- The center is prescribed before choosing the packet. The target c' is
the desired change of PDE starting label, in the original W coordinates. -/
theorem BandReady.realize (h : BandReady p n e a) {S : Family}
    (g : LaunchBase p e a (S.m e pde) c) (hp : Physical p pde (hitFrame (S.m e pde)))
    (hρ : 0 < p.ρ) (hR : R ∈ Ioc 0 (p.r/4)) (hc : ‖c‖ ≤ R/4)
    (hv : low p e c' = c') (hs : fluxLoss p e a ≤ 1/28)
    (hd : pulseEnergy p n e a (ext c') ≤ min 1 ((R/2)^2)) :
    ∃ u : W, ‖u‖ ≤ R ∧ clip n u = clip n (baseInput (S.m e pde) c) ∧
      ‖foot p S e pde u - c - c'‖ ≤ pulseError p e a*‖c'‖ := by
  obtain ⟨w,hw,hn,hk⟩ := h.pulse g (hd.trans (min_le_left _ _))
  have hb := (norm_tail_le w).trans (le_of_sq_le_sq (hn.trans
    (hd.trans (min_le_right _ _))) (half_pos hR.1).le)
  have hi : ‖baseInput (S.m e pde) c + tail w‖ ≤ R :=
    (norm_add_le _ _).trans (by linarith [g.input_bound])
  have ht := hi.trans hR.2
  refine ⟨_,hi,hw.clip_add _,(g.lift_pulse hw (hp.at_entrance hρ ht) ht hv hs).trans ?_⟩
  rw [pulseError,mul_assoc,returnPrice,add_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hk (by norm_num)) _) h.box.loss_nn

end FoldManifolds

