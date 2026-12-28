module
public import Solution.QuadRoot.Coercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The homogeneous tangent gains two orders uniformly off the constant mode
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}

namespace QuadCase
variable (h : QuadCase p)
include h

theorem entry_multiplier (g : RootDomain p δ) (hg : EntranceData p n κ₀)
    (hi : i ≤ p.h) (v₀ : W) (hb : 0 ≤ b) (hμ : 2 ≤ b*μ p j) :
    |lower p i (entryColumn p n κ₀ 0 v₀) j| ≤ b*|lower p i (ext v₀) j| := by
  have hc : |qb p| ≤ b*(μ p j - pb p) := by
    rw [h.second,abs_neg,abs_of_pos (by linarith [h.sections.1] : 0 < 1+4*p.b),h.first,
      sub_neg_eq_add,mul_add]
    linarith [h.small,mul_nonneg hb h.pos.le]
  have ht := sub_pos.mpr (h.sections.2.2.2.2.1.trans_le (μ_nonneg p j))
  have hf : |qb p/(μ p j - pb p)| ≤ b := by
    rw [abs_div,abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr hc
  rw [lower_coord p hi,lower_coord p hi,entryColumn,g.base_multiplier hg,ext_clip,P_apply]
  by_cases hx : keeps n j
  · rw [ite_eq_left hx,mul_left_comm,abs_mul]
    exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  · rw [ite_eq_right hx,mul_zero,mul_zero,abs_zero]
    exact mul_nonneg hb (abs_nonneg _)

theorem entry_base (g : RootDomain p δ) (hg : EntranceData p n κ₀)
    (hi : i ≤ p.h) (v₀ : W) :
    ‖lower p i (entryColumn p n κ₀ 0 v₀)‖ ≤ 2*‖lower p i (ext v₀)‖ := by
  refine norm_le_of_coords_mul (by norm_num) fun j => ?_
  rcases j with _ | j
  · simp [lower_coord p hi,entryColumn,g.base_multiplier hg]
  · apply h.entry_multiplier g hg hi _ (by norm_num)
    have h₁ := μ_mono p (show 1 ≤ j+1 by omega)
    rw [μ_pi p h.hπ 1] at h₁
    norm_num at h₁
    linarith

theorem entry_cut (g : RootDomain p δ) (hg : EntranceData p n κ₀)
    (hi : i ≤ p.h) (v₀ : W) (hb : 0 ≤ b) (hμ : 2 ≤ b*μ p m) :
    ‖lower p i (entryColumn p n κ₀ 0 v₀)‖ ≤
      2*‖P m (lower p i (ext v₀))‖ + b*‖lower p i (ext v₀)‖ := by
  let u := lower p i (entryColumn p n κ₀ 0 v₀)
  let v := lower p i (ext v₀)
  have hl : ‖P m u‖ ≤ 2*‖P m v‖ := by
    refine norm_le_of_coords_mul (by norm_num) fun j => ?_
    rw [P_apply,P_apply]
    split
    · have h₁ : |u j| ≤ 2*|v j| := by
        rcases j with _ | j
        · simp [u,v,lower_coord p hi,entryColumn,g.base_multiplier hg]
        · apply h.entry_multiplier g hg hi _ (by norm_num)
          have h₁ := μ_mono p (show 1 ≤ j+1 by omega)
          rw [μ_pi p h.hπ 1] at h₁
          norm_num at h₁
          linarith
      exact h₁
    · simp
  have hr : ‖u-P m u‖ ≤ b*‖v‖ := by
    refine norm_le_of_coords_mul hb fun j => ?_
    rw [lp.coeFn_sub,Pi.sub_apply,P_apply]
    split
    · rw [sub_self,abs_zero]
      exact mul_nonneg hb (abs_nonneg _)
    · rename_i hf
      unfold keeps pde at hf
      rw [sub_zero]
      exact h.entry_multiplier g hg hi _ hb
        (hμ.trans (mul_le_mul_of_nonneg_left (μ_mono p (by omega)) hb))
  have hn := norm_add_le (P m u) (u-P m u)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add hl hr)

end QuadCase

end FoldManifolds
