module
public import Solution.HeatMargin.Accurate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform estimates at every level for a fixed joint sequence
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

variable {d₀ : ℕ} {V₁ : ℝ → ℝ} {i : Test} {E₁ E₂ : ℝ} {w₂ : W}

variable {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}
namespace FixedPaired
variable (h : FixedPaired j₀ p.B R₀ S)
include h

set_option maxHeartbeats 900000 in
theorem heat_score (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hd : RootDomain (chosen p p.B R₀) δ)
    (hx : SmoothBox (chosen p p.B R₀) q.l q.K q.b q.C)
    (hm : ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ H,
      HeatFamily (chosen p p.B R₀) q.l q.K q.b q.C q.M δ N e H S)
    (hR : R ≤ R₀/4) (hθ : 0 ≤ theta S R) (hi : Joint ε ν₀)
    (hs : StrictRank p ε ν₀ (theta S R) ∨ (p.R.g = 0 ∧ Above (ratio p ε ν₀) 0)) :
    ∀ᶠ j in atTop, ∀ w : W, ‖w‖ ≤ R → ∀ α ∈ Icc 0 p.ρ, ∀ i,
      discrepancy (hitFamily S) i (ε j) (ν₀ j) α w ≤ 480*(ε j)^9 := by
  let p' := chosen p p.B R₀
  have hg : ForceJets p' q.l q.K q.b q.C q.M := q.domain.resize R₀
  obtain ⟨d,σ,hσ,hc,hr⟩ := hi.margin (p := p') hπ hB q.domain.order hθ j₀.age hs
  obtain ⟨U,hU,hu⟩ := hx.all_ranks hg hd hπ hB (d*2)
  have hv := margin_costs hg hπ hB hU hσ hθ hc z.positive N δ S.C₀
  have hw := h.passage.defects hg.toCutDomain hd hπ hB h.radius.1 q.block.tests.sections.2.1 hθ hσ
  have ha : 0 < 4*j₀.a := mul_pos (by norm_num) j₀.age
  filter_upwards [hr,hi.2.1.eventually hv,hi.2.1.eventually hw,hi.2.1.eventually hm,
    hi.2.1.eventually (h.top_age hR hσ),hi.2.1.eventually (Ioc_mem_nhdsGT h.small),
    hi.2.1.eventually (Ioc_mem_nhdsGT ha)] with j hj hv' hw' hm' ht he he' w h₀ α hα i
  obtain ⟨H,hH⟩ := hm'
  obtain ⟨h₁,h₂⟩ := hw' hj
  have h₃ := h₂ w (h₀.trans hR)
  have h₄ := inputDefect_nn p' S d (ε j) (ν₀ j) w
  exact h.level_score he hH hj.start hu (h₀.trans hR) hα he'.2 h₁ hv'.scale hv'.change
    (hv'.estimates (Real.exp_pos _).le h₄ h₃ (ht w h₀ α hα))
    (hv'.displacement h.radius.1.le h₄ h₃) i

end FixedPaired

end FoldManifolds

