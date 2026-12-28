module
public import Solution.SwingCost.Bounds
public import Solution.SmallGain.Choose
public import Solution.CenterTilt.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotation at a center with strict excess in the scaled age
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D' P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}
variable {P₁ P₂ : Col} {v₄ v₅ : D} {x₂ x₃ x₄ : E}


variable {W₃ W₄ W₅ W₆ : X} {χ Λ₀ : ℝ} {V₄ V₅ : Path}
variable {d' : ℝ}
variable {L₁ : E →L[ℝ] ℝ} {P₃ P₄ : Col} {v₆ v₇ : D}

theorem QuadCase.rotation (h : QuadCase p) (g : ForceJets p d₀ K b C M)
    (hB : 1 ≤ p.B) (hD : D₃ ∈ Ioc 0 (Real.exp (-1))) (h₁ : 0 < D₁)
    (hR : 0 < R) (hr : R < p.r) (hs : BendSpace p R D₀) (N D₂ : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {n m δ H u A φ κ₀ m₀ c P₁},
      Located p d₀ n m K b C M δ N e (drive p D₃ e) H u R A φ κ₀ m₀ c →
      HeatBasis p n e (Real.exp (D₂/e)) φ κ₀ (m₀.τ c) c P₁ → Split P₁ →
      p.b+D₁ ≤ e*(m₀.τ c) →
      leastSize P₁ ≤ expM p e (-(p.b+D₁/2)) ∧
      ∃ c', ‖c'-c‖ ≤ leastSize P₁*swingPrice p e ∧ low p e c' = c' ∧
        Rotates p e (m₀.τ c) P₁ (bentMap p n e φ κ₀ c c' (m₀.τ c) P₁) := by
  have hb := h.sections.1
  filter_upwards [h.choose_direction g hB hs.tiny h₁ D₂,
    age_wait h.hh hb (bendWait p),swing_room h.hh hb,
    swing_bounds g h.hπ hB (show 0 < p.b+D₁/2 by positivity) hD hR hr N] with
    e he ht hx hh n m δ H u A φ κ₀ m₀ c P₁ hg hp hl hu
  obtain ⟨hk,v,hv,hd⟩ := he (hg.track hg.site) hp hl hu hs.entry
  have hu' : p.b ≤ e*(m₀.τ c) := by linarith
  refine ⟨hk,hv.rotate hd hs (hx _ hu') (ht _ hu').2
    (fun _ hw => hg.transverse_bound hp hw) (fun d hd' hs' => hh hd hd' (hs'.trans ?_))⟩
  exact mul_le_mul_of_nonneg_right hk (by have := swingPrice_pos p hp.ep.1; positivity)

end FoldManifolds

