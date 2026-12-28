module
public import Solution.TurnTime.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transport of the complete model differential to the physical hit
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

namespace FixedPaths
variable (h : FixedPaths j₀ p.B R₀ S)
    (he : e ∈ Ioc 0 S.ε₀)
    (hb : HeatFamily (chosen p p.B R₀) l q.K b C M δ N e H S)
    (hr : HighRank (chosen p p.B R₀) (d*2) U)
    (hf : FootMatch (chosen p p.B R₀) S n m d e a P u u₀ w₀)
include h he hb hr hf

theorem transport_turn
    (ha : MarginCosts (chosen p p.B R₀) l b C M N δ e (Real.exp (S.C₀/e)) (U e) 0 σ j₀.a z.c)
    (hs : σ ≤ p.b/20) (ht : e ≤ 4*j₀.a)
    (hc : RotationBudget (chosen p p.B R₀) l b C M N δ e (Real.exp (S.C₀/e)) (expM p e (-σ))
      (U e) a)
    (hD : 0 ≤ pulseError (chosen p p.B R₀) e a)
    (hi : (S.m e n).τ u ∈ Ico 1 (last p e))
    (hp : HeatBasis (chosen p p.B R₀) n e (Real.exp (S.C₀/e)) (S.A e) (S.crit n) ((S.m e n).τ u) u P)
    (hl : Split P)
    (hT : u = u₀ ∨ Rotates (chosen p p.B R₀) e ((S.m e n).τ u) P
      (bentMap (chosen p p.B R₀) n e (S.A e) (S.crit n) u u₀ ((S.m e n).τ u) P)) :
    Split (hitDerivative S e m w₀ p.ρ) ∧ Beside e (hitDerivative S e m w₀ p.ρ)
      (bentMap (chosen p p.B R₀) n e (S.A e) (S.crit n) u u₀ ((S.m e n).τ u) P) := by
  obtain ⟨hm,hΔ⟩ := h.end_time he hb hr hf ha hs ht
  have hj : Subrank (J p e) m := by
    rcases hf.rank with rfl|rfl
    · exact .finite (J_pos _ _) hf.base.ge
    · exact .top _
  obtain ⟨ht',hq,Q,hb',hq'⟩ := hb.physical h.passage he hj hf.mem
    (right_mem_Icc.mpr q.block.tests.sections.2.1.le) hm
  exact ⟨hq,hb.turn_close hf.base hf.target hf.rank hr hf.room hc hD ht' hi hΔ hp hl hb' hq'
    hf.clock hf.leaf hT⟩

end FixedPaths

end FoldManifolds

