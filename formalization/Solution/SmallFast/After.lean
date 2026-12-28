module
public import Solution.SmallFast.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decay past the initial layer using the backward scalar condition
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


namespace Falling
variable (g : Falling p d₀ n K b C M δ N e a u R A φ κ₀ c v₀)
include g

theorem late_fast (hb : 1 ≤ bulkRate p e)
    (hw : (grain p e)⁻¹ ≤ Real.exp (bulkRate p e/2)) (ht : t ∈ Icc (past p e) u)
    (hs : past p e+1 ≤ t) :
    ‖roll p p.h (2/5) (past p e) (quadFast p n e φ κ₀ c v₀) t‖ ≤
      2*(‖roll p p.h (2/5) (past p e) (quadFast p n e φ κ₀ c v₀) (past p e+1)‖ +
        613*grain p e) := by
  have hi : p.h ∈ Icc (-p.h) p.h := ⟨by linarith [g.quad.hh],le_rfl⟩
  have hg := grain_pos p e
  let y := roll p p.h (2/5) (past p e) (quadFast p n e φ κ₀ c v₀)
  have h₀ := ((Diffusion.roll (g.fast_eq v₀) hi.2 (2/5)).restrict
    (show past p e ≤ past p e+1 by linarith) (hs.trans ht.2) le_rfl).mixed_peak
    (shifted_fast_gap g.quad.hπ ⟨by norm_num,by norm_num⟩)
    (show 0 ≤ 6*grain p e by positivity) (fun r hr => by
      have hr' : r ∈ Icc (past p e) u := ⟨by linarith [hr.1],hr.2⟩
      refine (FastDriven.loading g.orbit.box n hi _ _ _ hr').trans (add_le_add_right ?_ _)
      refine (g.cross_roll hi _ _ hr').trans ?_
      rw [roll_norm hi.2,lower_self]
      linarith only [g.slow_late (β := 2/5) (by linarith) hw (by linarith) hr' hr.1])
    ⟨hs,ht.2⟩
  rw [roll_zero hi.2,abs_mul,abs_of_pos (Real.exp_pos _)] at h₀
  linarith only [h₀,g.end_fast (β := 2/5) (by linarith),norm_Q_le (y (past p e+1))]

end Falling

end FoldManifolds

