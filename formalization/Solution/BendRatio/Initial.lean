module
public import Solution.BendRatio.Constants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coercivity of the entry equation for the difference of derivatives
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

theorem entry_load (v : W) :
    ‖lower p (-p.h) (bendAt p n e φ κ₀ c v₀ d v (past p e))‖ ≤
      (idealSize p+1)*grain p e*‖v‖ := by
  have hh : -p.h ≤ p.h := by linarith [g.quad.hh]
  have h := g.ideal v (i := -p.h) (.inl rfl) (left_mem_Icc.mpr g.stop.1)
  rw [roll_start] at h
  have hm := norm_le_norm_sub_add (lower p (-p.h) (bendAt p n e φ κ₀ c v₀ d v (past p e)))
    (lower p (-p.h) (bendIdeal p n e φ κ₀ c v₀ v (past p e)))
  rw [← lower_sub p hh] at hm
  have hi := hm.trans (add_le_add_left ((norm_lower_le _ hh _).trans (g.entry_error v)) _)
  linarith only [hi,h,mul_le_mul_of_nonneg_right g.unweighted (norm_nonneg v),
    mul_nonneg (grain_pos p e).le (norm_nonneg v)]

theorem dev_size : ‖baseDev p n κ₀ c‖ ≤ 3*R :=
  (g.quad.entry_deviation g.root.toRootDomain g.branch g.label g.loss).trans
    (mul_le_mul_of_nonneg_left g.radius (by norm_num))

theorem dev_absorb : 4*productScale p*‖baseDev p n κ₀ c‖ ≤ entryGap p := by
  have hi := mul_le_mul_of_nonneg_left g.dev_size (productScale_nonneg p)
  linarith only [hi,g.orbit.step.absorb]

theorem entry_size (v : W) :
    ‖lower p (-p.h) (bendFast p n e φ κ₀ c v₀ d v (past p e))‖ ≤
      bendInitial p*grain p e*‖v‖ := by
  have ht := EntryRow.coercive g.quad (g.start_law v) ⟨le_rfl,by linarith [g.quad.hh]⟩ g.dev_absorb
  apply le_of_mul_le_mul_left _ g.quad.pos
  rw [bendInitial,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ g.quad.pos.ne']
  linarith only [ht,g.entry_load v]

end Accurate

end FoldManifolds

