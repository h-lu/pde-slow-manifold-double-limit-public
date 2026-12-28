module
public import Solution.Observed.Conclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sections A, B and C for one family on the original reaction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

theorem FixedModel.sections_abc (u : FixedModel p K) (hm : SectionMargins p K) :
    ∃ C₀ > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ S, S.C₀ = C₀ ∧ FixedSelection u.model r S ∧
      ∃ (z : Corridor u.model) (j₀ : PathBounds z), ∀ᶠ E₀ in 𝓝[>] (0:ℝ),
        FixedPaired j₀ p.B r (S.narrow E₀) ∧
        SectionABC {p with r := r} K (hitFamily (S.narrow E₀)) ∧
        (p.R.f = (quadratic 2).f → Enlarged {p with r := r} K (hitFamily (S.narrow E₀))) := by
  obtain ⟨C₀,hC,h⟩ := u.fixed_sections hm
  obtain ⟨L,b,hs⟩ := u.common.box
  refine ⟨C₀,hC,?_⟩
  filter_upwards [h,u.model.fixed_paths u.costs.1] with r hh hr
  obtain ⟨S,hS,hf,ha⟩ := hh
  obtain ⟨z,j₀,hj⟩ := hr hf
  refine ⟨S,hS,hf,z,j₀,?_⟩
  filter_upwards [ha,hj] with E₀ h₁ h₂
  have hb := (u.common.extension.resize r).partB (u.common.actual.resize r) (hs.resize r) h₂.2
  exact ⟨h₂.1,⟨h₁.1.hitFamily,hb.hitFamily,hf.tangent u.costs.1 h₂.1.toFixedPaths⟩,h₁.2⟩

end FoldManifolds

