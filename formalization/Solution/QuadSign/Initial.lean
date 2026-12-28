module
public import Solution.QuadSign.Load
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The outward derivative has strictly negative initial fast mean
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
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}

namespace SurfaceTest
variable (g : SurfaceTest p d₀ n m K b C M δ N e a u R A φ κ₀ c v₀)
include g

theorem initial_mean :
    entryGap p * quadFast p n e φ κ₀ c v₀ (past p e) 0 ≤ -(3/2)*R^2 := by
  have hh := (abs_le.mp (g.quad.entry_mean g.root.toRootDomain g.branch g.label g.loss
    g.kept g.retain)).2
  have hr := mul_le_mul (mul_le_mul_of_nonneg_left g.radius (by norm_num : (0:ℝ) ≤ 6))
    g.small_entry (norm_nonneg _) (by linarith [g.orbit.step.posR])
  rw [g.fast_seed]
  linarith only [hh,hr,g.direction.pairing]

end SurfaceTest

theorem Principal.restrict_right (hy : Principal p n l u V y) (ht : t ∈ Icc l u) :
    Principal p n l t V y :=
  ⟨⟨hy.box.hh,hy.box.hπ,ht.1,hy.box.cont.mono (Icc_subset_Icc_right ht.2),
    fun _ hs => hy.box.light _ (Icc_subset_Icc_right ht.2 hs)⟩,
    Diffusion.restrict hy.law le_rfl ht.1 ht.2,hy.start⟩

theorem Principal.positive (hy : Principal p n l u V y) : 0 < y u 0 := by
  by_contra! hh
  have hc : ContinuousOn (fun r => y r 0) (Icc l u) :=
    (coeffCL 0).continuous.comp_continuousOn (Diffusion.cont hy.law)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hy.box.interval hc
    ⟨hh,show 0 ≤ y l 0 by rw [hy.start]; simp⟩
  exact (hy.restrict_right ht).nonzero he

end FoldManifolds

