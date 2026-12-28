module
public import Solution.Swing.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common choices preceding the rank and the terminal time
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


variable {W₃ W₄ W₅ W₆ : X} {χ Λ₀ : ℝ} {V₄ V₅ : Path}
variable {d' : ℝ}
variable {L₁ : E →L[ℝ] ℝ} {P₃ P₄ : Col} {v₆ v₇ : D}

theorem bend_space (p : Data) : ∃ D₀, ∀ᶠ R in 𝓝[>] (0:ℝ), BendSpace p R D₀ := by
  obtain ⟨D₀,hD,hp⟩ := (Eventually.and (Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1))
    (tiny_mul (pulseSize p) (by norm_num : (0:ℝ)<1/1000))).exists
  have hd := hD.1
  refine ⟨D₀,?_⟩
  filter_upwards [tiny_mul (entryLoss p) (by positivity : 0 < D₀/8000),
    tiny_mul (6*bendInitial p) (by norm_num : (0:ℝ)<1/10),
    tiny_mul (24*bendResponse p) (by norm_num : (0:ℝ)<1/100)] with R he hi hs
  exact ⟨hD,by linarith,he.le,by linarith,by linarith⟩

theorem Moderate.small_M (h : Moderate p φ) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hσ : 0 < σ) (hK : 0 < K) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), φ e*expM p e (-σ) ≤ K := by
  filter_upwards [h.reserve hB hπ (half_pos hσ),
    (expM_limit hπ hB (half_pos hσ)).eventually (ge_mem_nhds hK)] with e he ht
  exact (he (show σ/2+σ/2 ≤ σ by linarith) le_rfl (expM_pos _ _ _).le).trans ht

end FoldManifolds
