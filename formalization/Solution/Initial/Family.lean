module
public import Solution.Initial.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common families for the sharp set and arc limits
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

theorem PreparedModel.rate_radius (q : PreparedModel p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {B : ℝ} {S : Family} {z : Corridor q} {j₀ : PathBounds z},
      PairedPaths j₀ B r S → 0 < B →
      ∀ᶠ E in 𝓝[>] (0:ℝ), PartB (chosen p B r) (S.narrow E) := by
  filter_upwards [q.witness] with r hr B S z j₀ h hB using h.close_rates hB (hr h)

theorem local_paired {P : Data → Family → Prop}
    (hP : ∀ {p : Data} (q : PreparedModel p), q.branch.A ≤ q.block.Y →
      ∀ᶠ B in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {S : Family} {z : Corridor q} {j₀ : PathBounds z},
        PairedPaths j₀ B r S → ∀ᶠ E in 𝓝[>] (0:ℝ),
          PartA (chosen p B r) (S.narrow E) → PartB (chosen p B r) (S.narrow E) →
            P (chosen p B r) (S.narrow E)) :
    LocalResult P := by
  refine local_result_of_models fun p _ _ q hq => ?_
  refine ⟨400*q.cost,mul_pos (by norm_num) q.positive,?_⟩
  filter_upwards [q.local_plan le_rfl,hP q hq] with B hB hs
  obtain ⟨h₁,h₂,⟨u⟩⟩ := hB
  refine ⟨h₁,?_⟩
  filter_upwards [q.paired (u := u) h₂,q.rate_radius,hs] with r hr hh hi
  obtain ⟨S,hS,z,j₀,h⟩ := hr
  obtain ⟨E,hE,hE',hE₀⟩ := ((hi h).and ((hh h (zero_lt_one.trans_le h₁)).and
    (show ∀ᶠ E in 𝓝[>] (0:ℝ), E ∈ Ioc 0 S.ε₀ from Ioc_mem_nhdsGT h.small))).exists
  exact ⟨S.narrow E,hS,hE ((h.narrow hE₀).partA hq) hE'⟩

end FoldManifolds

