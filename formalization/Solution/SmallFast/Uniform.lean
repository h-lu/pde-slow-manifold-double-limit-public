module
public import Solution.SmallFast.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform weighted estimates for the direction used in the second variation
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


structure FastDirection (p : Data) (d₀ n : ℕ) (K b C M δ N e a u R A D₀ : ℝ)
    (φ : ℝ → ℝ) (κ₀ : Critical) (c v₀ : W) : Prop extends
    Falling p d₀ n K b C M δ N e a u R A φ κ₀ c v₀ where
  tiny : D₀ ∈ Ioc 0 1
  quick : 1 ≤ bulkRate p e
  weight : (grain p e)⁻¹ ≤ Real.exp (bulkRate p e/2)
  small : ∀ t ∈ Icc (past p e) u,
    ‖roll p p.h (2/5) (past p e) (quadFast p n e φ κ₀ c v₀) t‖ ≤ D₀

theorem QuadCase.fast_direction (h : QuadCase p) (hB : 1 ≤ p.B) (hD : D₀ ∈ Ioc 0 1) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {d₀ n : ℕ} {K b C M δ N a u R A : ℝ} {φ κ₀ c v₀},
      Falling p d₀ n K b C M δ N e a u R A φ κ₀ c v₀ →
      entryLoss p*R ≤ D₀/8000 → FastDirection p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ := by
  obtain ⟨m,hm,hμ⟩ := choose_prefix h.hπ hD.1
  have hi := grain_limit (by linarith [h.hh] : 0 < p.h) h.hπ hB
  have hj := hi.const_mul ((q p m)^p.h*bulkSize p)
  rw [mul_zero] at hj
  have hp := hD.1
  filter_upwards [hi.eventually (ge_mem_nhds (by positivity : 0 < D₀/2000)),
    hj.eventually (ge_mem_nhds (by positivity : 0 < D₀/8000)),bulkRate_large h.hπ hB 1,
    bulkRate_large h.hπ hB (D₀/2000)⁻¹,bulkRate_weight h.hπ hB]
    with e he hj h₁ h₂ h₃ d₀ n K b C M δ N a u R A φ κ₀ c v₀ hg hr
  refine ⟨hg,hD,h₁,h₃,fun _ ht =>
    hg.strong_fast h₁ h₃ hp (hg.entry_tiny hp hr hm hμ hj) he ?_ ht⟩
  exact (inv_le_comm₀ (zero_lt_one.trans_le h₁) (by positivity)).mpr h₂

end FoldManifolds
