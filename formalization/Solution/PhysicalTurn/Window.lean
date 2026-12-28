module
public import Solution.PhysicalTurn.Transfer
public import Solution.HeatMargin.Scalars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The admissible timing tolerance before choosing either rank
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

theorem turn_window (g : ForceJets p l K b C M) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hσ : 0 < σ) (δ c : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), TurnWindow p l b C δ e (Real.exp (c/e)) (expM p e (-σ)) := by
  have h₀ := (Moderate.root_rate hB _ g.lip_nonneg).mul (Moderate.const hB 2)
  have h₁ := (Moderate.const hB 32).mul ((Moderate.const hB 2).plus
    ((Moderate.const hB 3).mul (Moderate.motion g hB δ)) hB)
  have h₂ := (Moderate.const hB (32*moveCost (forceLip p l b C))).mul (Moderate.unit_price hB (Moderate.exp hB c))
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/640),
    (expM_limit hπ hB hσ).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    h₀.absorb hπ hB hσ,h₁.to_pow hπ hB hσ 2,h₂.to_pow hπ hB hσ 1] with e he ha hx hv hw
  refine ⟨⟨expM_pos _ _ _,ha⟩,by rw [← mul_assoc]; exact hx,by linarith only [hv],
    by linarith only [hw],?_⟩
  have hi := pow_le_pow_of_le_one he.1.le (show e ≤ 1 by linarith [he.2]) (show 2 ≤ 9 by decide)
  linarith only [hi,mul_le_mul_of_nonneg_left he.2 he.1.le]

end FoldManifolds
