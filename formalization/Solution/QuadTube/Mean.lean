module
public import Solution.QuadTube.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Short left extension and uniform nonconstant bounds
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

namespace QuadPrefix
variable (g : QuadPrefix p n e R A u x z f)
include g

theorem mean_force (ht : t ∈ Icc (past p e) u) : |f t 0| ≤ 1 := by
  rw [g.src t ht]
  exact g.step.toQuadSpace.loaded_mean n
    (clock_le p g.step.hh g.step.he (Icc_subset_Icc_right g.stop ht))
    (g.bound _ ht).1 (g.bound _ ht).2 (g.slow _ ht).2 (g.slow _ ht).1

theorem mean_early (ht : t ∈ Icc (past p e) u) (hs : t ≤ 0) :
    x t 0 ≤ x (past p e) 0 - past p e := by
  have hc : ContinuousOn (fun r => x r 0-x (past p e) 0-(r-past p e)) (Icc (past p e) u) :=
    (g.mean_cont.sub continuousOn_const).sub (continuousOn_id.sub continuousOn_const)
  have hi := nonpos_of_deriv_on_positive hc (by simp) (fun r hr _ => by
    exact ⟨_,sub_nonpos.mpr ((le_abs_self _).trans
      (g.mean_force (Ioo_subset_Icc_self hr))),
      (g.mean_diff hr |>.sub_const _).sub ((hasDerivAt_id' r).sub_const _)⟩) ht
  linarith

theorem waves (h₀ : ‖Q (x (past p e))‖ ≤ 3*R) (ht : t ∈ Icc (past p e) u) :
    ‖Q (x t)‖ ≤ 9*R := by
  have hk (j : ℕ) : (1:ℝ) ≤ if j = 0 then μ p 1 else μ p j := by
    have he : (1:ℝ) = μ p 1 := by rw [μ_pi p g.step.hπ]; norm_num
    split
    · exact he.le
    · rename_i hj
      exact he.le.trans (μ_mono p (by omega))
  have hh := g.heat.fluctuation.estimate one_pos hk
    (show 0 ≤ 6*R by linarith [g.step.posR]) (fun s hs => by
      rw [Function.comp_apply,g.src s hs]
      exact g.step.toQuadSpace.loaded_Q n
        (clock_le p g.step.hh g.step.he (Icc_subset_Icc_right g.stop hs))
        (g.bound _ hs).1 (g.bound _ hs).2 (g.slow _ hs).2) ht
  rw [Function.comp_apply,Function.comp_apply,div_one] at hh
  have h₁ := mul_le_of_le_one_left (norm_nonneg (Q (x (past p e))))
    (Real.exp_le_one_iff.mpr (show -1*(t-past p e) ≤ 0 by linarith [ht.1]))
  linarith

end QuadPrefix

end FoldManifolds

