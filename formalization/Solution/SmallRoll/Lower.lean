module
public import Solution.SmallRoll.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform lower bound on the averaged square and finite-prefix recovery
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


theorem prefix_recover (hi : i ≤ p.h) (hm : 0 < m) (v : X) :
    ‖P m v‖ ≤ (q p m)^((p.h-i)/2)*‖lower p i v‖ := by
  apply norm_le_of_coords_mul (Real.rpow_pos_of_pos (q_pos _ _) _).le
  intro j
  rw [P_apply]
  split
  · rename_i hj
    have hj' : j ≤ m := (hj.resolve_left hm.ne').le
    rw [lower_coord _ hi,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _),← mul_assoc]
    apply le_mul_of_one_le_left (abs_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (q_pos p j).le (q_mono p hj') (by linarith))
      (Real.rpow_pos_of_pos (q_pos _ _) _).le)
    rw [← Real.rpow_add (q_pos _ _),show (p.h-i)/2+(i-p.h)/2 = 0 by ring,Real.rpow_zero]
  · rw [abs_zero]
    exact mul_nonneg (Real.rpow_pos_of_pos (q_pos _ _) _).le (abs_nonneg _)

theorem NearUnit.square (h : NearUnit p n e E₀ φ κ₀ u c P₁ v₄) (hh : 0 ≤ p.h) :
    grain p e/4 ≤ ‖lower p 0 (ext (unitLabel p e v₄))‖^2 := by
  let v := unitLabel p e v₄
  have hi := prefix_recover hh (J_pos p e) (ext v)
  rw [← ext_clip,show clip (J p e) v = v from unitLabel_fixed _ _ _,norm_ext,sub_zero] at hi
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (h.extent.1.trans hi) 2
  rw [mul_pow,← Real.rpow_mul_natCast (q_pos _ _).le,
    show p.h/2*((2:ℕ):ℝ) = p.h by norm_num,← grain_inv p e,
    inv_mul_eq_div,le_div_iff₀ (grain_pos _ _)] at hs
  unfold v at hs
  linarith

end FoldManifolds

