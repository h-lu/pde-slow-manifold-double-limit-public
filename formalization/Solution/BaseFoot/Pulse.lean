module
public import Solution.BaseFoot.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The high pulse leaves a prescribed PDE foot and identical finite inputs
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

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}

theorem FootBudget.pulse (h : FootBudget p l b C M N e D₀ a)
    (hp : PassageFamily p K S) (he : e ∈ Ioc 0 S.ε₀) (hρ : 0 < p.ρ)
    (hg : LaunchBase p e a (S.m e pde) u) (hR : R ∈ Ioc 0 (p.r/4))
    (hu : ‖u‖ ≤ R/4) (hn : BandReady p n e a)
    (hr : 1/(n:ℝ)^d ≤ expM p e (-(4*p.b)))
    (hl : low p e u₀ = u₀) (hs : Split P) (ht : leastSize P ≤ expM p e (-p.b))
    (hx : ‖u₀-u‖ ≤ leastSize P*swingPrice p e)
    (h₁ : fluxLoss p e a ≤ 1/28)
    (h₂ : pulseEnergy p n e a (ext (u₀-u)) ≤ min 1 ((R/2)^2)) :
    ∃ w, ‖w‖ ≤ R ∧ clip n w = clip n (baseInput (S.m e pde) u) ∧
      FootMatch p S n pde d e a P u u₀ w := by
  have hv : low p e (u₀-u) = u₀-u := by
    rw [low,clip_sub,show clip (J p e) u₀ = u₀ from hl,show clip (J p e) u = u from hg.fixed]
  obtain ⟨w,hw,hi,hf⟩ := hn.realize hg (hp.physical_hits hg.radius e he pde) hρ hR hu hv h₁ h₂
  refine ⟨w,hw,hi,h.matching hp he hρ hg (by linarith [hR.2,hR.1]) hn (Or.inr rfl)
    (hw.trans hR.2) hl hs ht hx (add_le_add hr ?_)⟩
  rw [sub_sub_sub_cancel_right,norm_sub_rev] at hf
  exact hf.trans (mul_le_mul_of_nonneg_left hx hn.error_nn)

end FoldManifolds

