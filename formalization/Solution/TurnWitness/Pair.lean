module
public import Solution.TurnWitness.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two observations of the unperturbed input and one observation of the pulse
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
variable {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {t' u'' : ℝ}

structure RotationControl (p : Data) (l : ℕ) (b C M N δ e c D₀ σ r T a : ℝ) : Prop where
  early : e ≤ 4*r
  tiny : e ∈ Ioc 0 (1/6)
  slack : σ ≤ p.b/20
  flux : fluxLoss p e a ≤ 1/28
  margin : MarginCosts p l b C M N δ e (Real.exp (c/e)) D₀ 0 σ r T
  motion : RotationBudget p l b C M N δ e (Real.exp (c/e)) (expM p e (-σ)) D₀ a
  foot : FootBudget p l b C M N e D₀ a

namespace FixedPaths
variable (h : FixedPaths j₀ p.B R₀ S)
    (he : e ∈ Ioc 0 S.ε₀)
    (hb : HeatFamily (chosen p p.B R₀) l q.K b C M δ N e H S)
    (hr : HighRank (chosen p p.B R₀) (d*2) U)
    (hc : RotationControl (chosen p p.B R₀) l b C M N δ e S.C₀ (U e) σ j₀.a z.c a)
    (hn : BandReady (chosen p p.B R₀) n e a)
    (hd : 1/(n:ℝ)^d ≤ expM p e (-(5*p.b)))
    (hR : R ∈ Ioc 0 (R₀/4))
include h he hb hr hc hn hd hR

theorem paired_observations
    (hg : LaunchBase (chosen p p.B R₀) e a (S.m e pde) u)
    (hu : ‖u‖ ≤ R/4) (hi : (S.m e n).τ u ∈ Ico 1 (last p e))
    (hp : HeatBasis (chosen p p.B R₀) n e (Real.exp (S.C₀/e)) (S.A e) (S.crit n) ((S.m e n).τ u) u P)
    (hl : Split P) (ht : leastSize P ≤ expM p e (-p.b))
    (hx : ‖u₀-u‖ ≤ leastSize P*swingPrice p e) (hz : low p e u₀ = u₀)
    (hturn : Rotates (chosen p p.B R₀) e ((S.m e n).τ u) P
      (bentMap (chosen p p.B R₀) n e (S.A e) (S.crit n) u u₀ ((S.m e n).τ u) P))
    (hE : pulseEnergy p n e a (ext (u₀-u)) ≤ min 1 ((R/2)^2)) :
    RotationWitness (chosen p p.B R₀) S e n R := by
  have hρ := q.block.tests.sections.2.1
  have h₀ := hd.trans (expM_mono p e (show -(5*p.b) ≤ -(4*p.b) by linarith [q.domain.entry]))
  obtain ⟨hw,hf⟩ := hc.foot.nominal h.passage he hρ hb hg hR hu hn hr hd hl ht
  obtain ⟨w,hw',hclip,hf'⟩ := hc.foot.pulse h.passage he hρ hg hR hu hn h₀ hz hl ht hx hc.flux hE
  obtain ⟨hq,hq'⟩ := h.transport_turn he hb hr hf' hc.margin hc.slack hc.early hc.motion
    hn.error_nn hi hp hl (Or.inr hturn)
  refine ⟨_,w,hw,hw',hclip,fun m hm => ?_⟩
  obtain ⟨hs,hs'⟩ := h.transport_turn he hb hr (hf m hm) hc.margin hc.slack hc.early hc.motion
    hn.error_nn hi hp hl (Or.inl rfl)
  rw [bent_same] at hs'
  exact hturn.transfer hc.tiny hs hq hs' hq'

end FixedPaths

end FoldManifolds
