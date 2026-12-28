module
public import Solution.FixedPath.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entry and arc limits at the given value of B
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

theorem PreparedModel.fixed_paths (q : PreparedModel p) (hB : 1 ≤ p.B) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {S : Family}, FixedSelection q r S →
      ∃ (z : Corridor q) (j₀ : PathBounds z),
        ∀ᶠ E₀ in 𝓝[>] (0:ℝ), FixedPaired j₀ p.B r (S.narrow E₀) ∧
          PartB {p with r := r} (S.narrow E₀) := by
  obtain ⟨z⟩ := q.corridor
  obtain ⟨j₀,j₁⟩ := z.comparison_plan
  obtain ⟨j₁⟩ := j₁
  filter_upwards [j₀.room p.B,j₁.tubes,q.fixed_witness] with r hr ht hw S h
  obtain ⟨D,hD⟩ := (h.control hr).exists
  obtain ⟨E,hE⟩ := (hD.paired ht).exists
  refine ⟨z,j₀,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hE.small,hE.close_rates (zero_lt_one.trans_le hB) (hw hE)]
    with E₀ he hb using ⟨hE.narrow he,hb⟩

end FoldManifolds

