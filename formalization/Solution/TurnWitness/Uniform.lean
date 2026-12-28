module
public import Solution.TurnWitness.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform control chosen before the ranks and target labels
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

theorem rotation_control (g : ForceJets p l K b C M) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hp : 0 < p.r) (hU : Moderate p U) (hD : D₃ ∈ Ioc 0 (Real.exp (-1)))
    (hr : 0 < r) (hT : 0 < T) (N δ c : ℝ) :
    ∃ σ > 0, ∀ᶠ e in 𝓝[>] (0:ℝ),
      RotationControl p l b C M N δ e c (U e) σ r T (drive p D₃ e) := by
  have hb := g.entry
  obtain ⟨σ,hσ,hs⟩ := exists_between (lt_min (show 0 < p.b/20 by positivity) (half_pos hr))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  refine ⟨σ,hσ,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show 0 < 4*r by positivity),
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/6),
    (Moderate.const hB 1).flux g hB hπ hD (by norm_num : (0:ℝ)<1/28),
    margin_costs g hπ hB hU hσ (le_refl 0) (show 3*σ ≤ 2*r by linarith) hT N δ c,
    rotation_budget g hπ hB hb hU hD ⟨hσ,h₁.le⟩ N δ c,
    foot_budget g hπ hB hb hp hU hD N] with e he hi hf hm ht hw
  exact ⟨he.2,hi,h₁.le,by simpa using hf,hm,ht,hw⟩

end FoldManifolds

