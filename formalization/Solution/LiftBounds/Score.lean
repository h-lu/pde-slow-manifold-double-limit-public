module
public import Solution.LiftBounds.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common finite estimate for both discrepancies before taking suprema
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

def inputDefect (p : Data) (S : Family) (d : ℕ) (e : ℝ) (n : ℕ) (w : W) :=
  1/(n:ℝ)^d + ‖foot p S e n w - foot p S e pde w‖

theorem PassageFamily.foot_lt (hp : PassageFamily p K S) (he : e ∈ Ioc 0 S.ε₀)
    (hr : 0 < p.r) (hρ : 0 < p.ρ) (hw : ‖w₀‖ ≤ p.r/4) (n : ℕ) :
    ‖foot p S e n w₀‖ < p.r :=
  ((hp.physical_hits hr e he n).at_entrance hρ hw).foot

theorem HeatFamily.score (h : HeatFamily p l K b C M δ N e H S) (hp : PassageFamily p K S)
    (he : e ∈ Ioc 0 S.ε₀) (hn : J p e ≤ n) (hr : HighRank p (d*2) U)
    (hd : 1/(n:ℝ)^d ≤ p.r) (hρ : 0 < p.ρ) (hw : ‖w₀‖ ≤ p.r/4) (hα : α ∈ Icc 0 p.ρ)
    (ht : 1 ≤ hitMoment S e pde w₀ α) (hs : 1 ≤ hitMoment S e n w₀ α)
    (ha : a ∈ Ioc 0 (1/4)) (hΔ : |hitMoment S e n w₀ α-hitMoment S e pde w₀ α| ≤ a^2)
    (hm : (2+3*lateMove p l b C δ e)*a ≤ e^10)
    (hx : accurate p l b C M N (inputDefect p S d e n w₀) e (Real.exp (S.C₀/e)) (U e)
      a (hitMoment S e pde w₀ α)) (i : Test) :
    discrepancy (hitFamily S) i e n α w₀ ≤ 480*e^9 := by
  obtain ⟨ht',hq',P',hB',hb'⟩ := h.physical hp he (.top _) hw hα ht
  obtain ⟨hs',hq,P,hB,hb⟩ := h.physical hp he (.finite (J_pos _ _) hn) hw hα hs
  have hf := hp.foot_lt he (h.data n).data.root.radius hρ hw
  have h₀ : MatchedLabels p n e (foot p S e n w₀) (foot p S e pde w₀) :=
    ⟨hn,hf n,hf pde,low_idem _ _ _,low_idem _ _ _⟩
  exact both_tests (h.data pde) (h.data n).entrance h₀
    ⟨he.1,he.2.trans hp.selection.1.2.1.2.le⟩ hr hd ha ht' hs' hΔ hB hB' hq hq' hb hb' hm hx i

end FoldManifolds
