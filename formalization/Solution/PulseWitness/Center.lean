module
public import Solution.PulseScale.Rank
public import Solution.CenterAge.Uniform
public import Solution.SwingCost.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical witnesses in the rank band from a center of excess age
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


theorem FixedPaths.from_center (h : FixedPaths j₀ p.B R₀ S)
    (hQ : QuadCase (chosen p p.B R₀)) (hB : 1 ≤ p.B)
    (hD : D₃ ∈ Ioc 0 (Real.exp (-1))) (hs : R₀ ≤ p.d/2)
    (hR : R ∈ Ioc 0 (R₀/4)) (h₀ : R₁ ∈ Ioc 0 (R/4))
    (h₁ : 0 < D₁) (hx : BendSpace (chosen p p.B R₀) R₁ D₀)
    (hr : HighRank (chosen p p.B R₀) (d*2) U)
    (hd : 5*p.b ≤ (d:ℝ)*γ) (N : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {n m H δ σ t L}, e ∈ Ioc 0 S.ε₀ →
      RankBand p γ (D₁/4) e n → BandReady (chosen p p.B R₀) n e (drive p D₃ e) →
      HeatFamily (chosen p p.B R₀) q.l q.K q.b q.C q.M δ N e H S →
      RotationControl (chosen p p.B R₀) q.l q.b q.C q.M N δ e S.C₀ (U e) σ j₀.a z.c
        (drive p D₃ e) →
      ∀ u, Located (chosen p p.B R₀) q.l n m q.K q.b q.C q.M δ N e (drive p D₃ e) H t R₁ L
        (S.A e) (S.crit n) (S.m e n) u →
      p.b+D₁ ≤ e*(S.m e n).τ u → RotationWitness (chosen p p.B R₀) S e n R := by
  have hg : ForceJets (chosen p p.B R₀) q.l q.K q.b q.C q.M := q.domain.resize R₀
  have h₃ : R₁ < R₀ := by linarith [h₀.2,h₀.1,hR.2]
  obtain ⟨_,_,hk⟩ := h.passage.selection.2.2
  filter_upwards [hQ.rotation hg hB hD h₁ h₀.1 h₃ hx N S.C₀,
    energy_margin q.domain.order (show p.L = Real.pi from hQ.hπ) hB hD h₁ hR.1 γ] with
    e ht hE n m H δ σ t L he ha hn hb hc u hu hw
  have hi : 1 ≤ (S.m e n).τ u := by
    apply le_of_mul_le_mul_left _ he.1
    rw [mul_one]
    linarith [show e ≤ p.b from hn.box.he.2]
  obtain ⟨P,hp,hl⟩ := hb.terminal_basis h.passage he hn.above (hu.open_mem hu.site) hu.site.1 hi
    hc.motion.final
  obtain ⟨hj,u₀,hΔ,hz,hr'⟩ := ht hu hp hl hw
  have hbase : LaunchBase (chosen p p.B R₀) e (drive p D₃ e) (S.m e pde) u :=
    ⟨hn.box,hQ.hπ,hs,⟨clip_pde _,(hu.open_mem hu.site).2⟩,hu.site.1,_,_,((hk e he).2 pde).2⟩
  exact h.paired_observations he hb hr hc hn (ha.high_order hd) hR hbase (hu.site.2.trans h₀.2)
    ⟨hi,(hu.step hu.site).2⟩ hp hl (hj.trans (expM_mono _ _ (by change -(p.b+D₁/2) ≤ -p.b; linarith)))
    hΔ hz hr' (hE ha hj hΔ)

end FoldManifolds
