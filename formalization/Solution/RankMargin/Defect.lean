module
public import Solution.RankMargin.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform control of the two entrance errors at the selected rank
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

variable {σ θ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}

theorem PassageFamily.defects (h : PassageFamily p K S)
    (g : CutDomain p l K b C) (hd : RootDomain p δ) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hr : 0 < p.r) (hρ : 0 < p.ρ) (hθ : 0 ≤ θ) (hσ : 0 < σ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {n d}, RankSlack p θ σ d e n →
      1/(n:ℝ)^d ≤ p.r ∧ ∀ w : W, ‖w‖ ≤ p.r/4 →
        inputDefect p S d e n w ≤ expM p e (-θ-9*σ) := by
  obtain ⟨c,_,h₁⟩ := h.inputs g hd (zero_lt_one.trans_le hB) hr hρ
  have hm := (Moderate.const hB 1).plus
    (Moderate.label_cost hB l b C S.C₀).absolute hB
  filter_upwards [h₁,hm.below hπ hB hσ,(expM_limit hπ hB hσ).eventually (ge_mem_nhds hr)]
    with e he hx he' n d hn
  refine ⟨hn.power.trans ((expM_mono _ _ (by linarith : -(θ+10*σ) ≤ -σ)).trans he'),fun w hw => ?_⟩
  exact hn.defect (he n w hw _ ⟨le_rfl,by linarith [g.order]⟩) ((le_abs_self _).trans hx)

theorem inputDefect_nn (p : Data) (S : Family) (d : ℕ) (e : ℝ) (n : ℕ) (w : W) :
    0 ≤ inputDefect p S d e n w := by unfold inputDefect; positivity

end FoldManifolds

