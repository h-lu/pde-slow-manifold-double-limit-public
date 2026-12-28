module
public import Solution.PulseWitness.Center
public import Solution.QuadTube.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A fixed age excess over the entire range of retained ranks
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

variable {D₇ D₈ ε₀ R₁ D₉ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}


theorem FixedPaired.ranked_centers (h : FixedPaired j₀ p.B R₀ S)
    (hB : 1 ≤ p.B) (hD : D₃ ∈ Ioc 0 (Real.exp (-1))) (hf : FlatPair p.R)
    (hi : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (past p e) (S.endA e), |S.A e t| ≤ p.d)
    (ho : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n,
      ObservedStart (chosen p p.B R₀) n e (S.A e) (S.crit n) (S.m e n))
    (hx : QuadSpace (chosen p p.B R₀) R₁ L) (hr : R₁ < R₀)
    (hs : BendSpace (chosen p p.B R₀) R₁ D₀) (δ N : ℝ) :
    ∃ D₁ > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {n H}, e ∈ Ioc 0 S.ε₀ →
      BandReady (chosen p p.B R₀) n e (drive p D₃ e) →
      HeatFamily (chosen p p.B R₀) q.l q.K q.b q.C q.M δ N e H S →
      ∃ m t u, Located (chosen p p.B R₀) q.l n m q.K q.b q.C q.M δ N e (drive p D₃ e) H t R₁ L
        (S.A e) (S.crit n) (S.m e n) u ∧ p.b+D₁ ≤ e*(S.m e n).τ u := by
  have hg : ForceJets (chosen p p.B R₀) q.l q.K q.b q.C q.M := q.domain.resize R₀
  obtain ⟨D₁,h₁,η,hη,hc⟩ := h.older_center (l:=q.l) (K:=q.K) (b:=q.b) (C:=q.C) (M:=q.M)
    (δ:=δ) (N:=N) (A:=L) hf hx.hπ hx.posR hr hs.loss
  obtain ⟨C',_,hk⟩ := h.passage.selection.2.2
  obtain ⟨t,ht,_,_,hl⟩ := h.passage.local_graph
  refine ⟨D₁,h₁,?_⟩
  filter_upwards [hc,hi,ho,hx.initial_margin hB C',middle_cut hx.hπ hB,
    center_costs hg hB hD hx.posR hη.1] with e h₀ hi' ho' hx' hm hh n H he hn hb
  obtain ⟨m,hm⟩ := hm
  have hu := hx'.2 _ _ (hk e he).1 hi'
  have hchart : CenterChart (chosen p p.B R₀) q.l n m q.K q.b q.C q.M δ N e (drive p D₃ e)
      H t R₁ L (S.A e) (S.crit n) (S.m e n) :=
    ⟨hb.data n,ho' n,(hl e he n).1,ht,hx'.1,hu,hn.box,hn.above,hm,hr⟩
  exact ⟨m,t,h₀ hchart hh⟩

end FoldManifolds
