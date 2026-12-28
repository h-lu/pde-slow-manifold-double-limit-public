module
public import Solution.SmallGain.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selecting a near-minimizer at every sufficiently old center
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


theorem QuadCase.choose_direction (h : QuadCase p) (g : ForceJets p d₀ K b C M)
    (hB : 1 ≤ p.B) (hD : D₀ ∈ Ioc 0 1) (h₁ : 0 < D₁) (D₂ : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {n u c φ κ₀ P₁ δ N a R A},
      QuadTrack p d₀ n K b C M δ N e a u R A φ κ₀ c →
      HeatBasis p n e (Real.exp (D₂/e)) φ κ₀ u c P₁ → Split P₁ →
      p.b+D₁ ≤ e*u → entryLoss p*R ≤ D₀/8000 →
      leastSize P₁ ≤ expM p e (-(p.b+D₁/2)) ∧
      ∃ v, NearUnit p n e (Real.exp (D₂/e)) φ κ₀ u c P₁ v ∧
        FastDirection p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c (unitLabel p e v) := by
  filter_upwards [gain_costs g hB h.hπ h.sections.1 h₁ D₂,h.fast_direction hB hD] with
    e he ht n u c φ κ₀ P₁ δ N a R A hg hb hs hu hr
  obtain ⟨h₂,h₃,h₄⟩ := he hb hs hg.toColumnData hg.branch ((J_pos p e).trans_le hg.rank)
    hg.label hg.stop hu
  obtain ⟨v,hv⟩ := hb.near_unit hs h₃
  exact ⟨h₂,v,hv,ht (hv.falling hg h₄) hr⟩

end FoldManifolds

