module
public import Solution.FastBridge.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bounded solution operator for one backward and all remaining forward rows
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

structure FastGap (ν : ℕ → ℝ) : Prop where
  mean : ν 0 ≤ -(1/100)
  rows : ∀ j, 0 < j → 1/2 ≤ ν j

theorem shifted_fast_gap (hπ : p.L = Real.pi) (hb : b ∈ Icc (1/100) (1/2)) :
    FastGap (fun j => μ p j + -b) := by
  refine ⟨by simp only [μ_zero]; linarith [hb.1],fun j hj => ?_⟩
  rw [μ_pi p hπ]
  nlinarith [show (1:ℝ) ≤ j from Nat.one_le_cast.mpr hj,hb.2]

namespace Diffusion
variable (h : Diffusion ν l u x f) (hg : FastGap ν)
include h hg

theorem stable_rows (hB : 0 ≤ B) (hf : ∀ r ∈ Icc l u, ‖Q (f r)‖ ≤ B) (ht : t ∈ Icc l u) :
    ‖Q (x t)‖ ≤ ‖Q (x l)‖ + 2*B := by
  have hz (j : ℕ) : 1/2 ≤ if j = 0 then ν 1 else ν j := by
    split
    · exact hg.rows _ Nat.one_pos
    · next hj => exact hg.rows _ (Nat.pos_of_ne_zero hj)
  exact (h.fluctuation.uniform_bound (by norm_num) hz hB hf ht).trans_eq
    (by simp only [Function.comp_apply]; ring)

theorem mixed_peak (hB : 0 ≤ B) (hf : ∀ r ∈ Icc l u, ‖f r‖ ≤ ‖x r‖/1000 + B)
    (ht : t ∈ Icc l u) :
    ‖x t‖ ≤ 2*(|x u 0| + ‖Q (x l)‖ + 102*B) := by
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.order) h.cont.norm
  have hc (r : ℝ) (hr : r ∈ Icc l u) : ‖f r‖ ≤ ‖x s‖/1000 + B :=
    (hf r hr).trans (add_le_add_left (div_le_div_of_nonneg_right (hm hr) (by norm_num)) _)
  have ha : 0 ≤ ‖x s‖/1000+B := by positivity
  have hv := h.reverse_row (by norm_num) hg.mean ha (fun _ hr =>
    (coord_le _ _).trans (hc _ hr)) hs
  have hw := h.stable_rows hg ha (fun _ hr => (norm_Q_le _).trans (hc _ hr)) hs
  exact (show ‖x t‖ ≤ ‖x s‖ from hm ht).trans
    (by linarith only [split_norm (x s),hv,hw,norm_nonneg (x s)])

end Diffusion

end FoldManifolds

