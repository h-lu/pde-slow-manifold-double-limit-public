module
public import Solution.BendRatio.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds after subtraction of the scalar principal response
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

namespace Accurate
variable (g : Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d)
include g

theorem response (v : W) :
    2*(‖lower p (-p.h) (Q (bendFast p n e φ κ₀ c v₀ d v (past p e)))‖ +
      102*((idealSize p+1)*grain p e*‖v‖)) ≤ bendResponse p*grain p e*‖v‖ := by
  rw [lower_Q (by linarith [g.quad.hh]),bendResponse]
  linarith only [(norm_Q_le _).trans (g.entry_size v)]

omit g in
theorem source_nn (p : Data) (e : ℝ) (v : W) :
    0 ≤ (idealSize p+1)*grain p e*‖v‖ :=
  mul_nonneg (mul_nonneg (by linarith [idealSize_nn p]) (grain_pos _ _).le) (norm_nonneg _)

variable (hy : Principal p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c)) y)
include hy

theorem matched_size (v : W) (ht : t ∈ Icc (past p e) u) :
    let x := bendFast p n e φ κ₀ c v₀ d v
    ‖roll p (-p.h) (1/5) (past p e) (x-terminalRatio x y u • y) t‖ ≤
      bendResponse p*grain p e*‖v‖ :=
  ((g.fast_law v).principal g.orbit.box hy ⟨le_rfl,by linarith [g.quad.hh]⟩
    ⟨by norm_num,by norm_num⟩ (source_nn p e v)
    (fun _ hr => g.source v (Or.inl rfl) hr) ht).trans (g.response v)

theorem ratio_bound (v : W) :
    |terminalRatio (bendFast p n e φ κ₀ c v₀ d v) y u| ≤
      bendRatioBound p*grain p e*‖v‖ := by
  have hh : -p.h ≤ p.h := by linarith [g.quad.hh]
  have h := ((g.fast_law v).ratio g.orbit.box hy ⟨le_rfl,hh⟩
    (b := 1/5) ⟨by norm_num,by norm_num⟩ (source_nn p e v)
    (fun _ hr => g.source v (.inl rfl) hr)).trans (g.response v)
  have hi := (coord_le _ 0).trans (g.entry_size v)
  rw [lower_coord p hh,q_zero,Real.one_rpow,one_mul] at hi
  unfold bendRatioBound
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp hi).1,(abs_le.mp hi).2]

end Accurate

end FoldManifolds
