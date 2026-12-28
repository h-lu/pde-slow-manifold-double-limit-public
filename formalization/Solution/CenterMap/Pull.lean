module
public import Solution.OuterProbe.Rates
public import Solution.PulseMove.Pulse
public import Solution.Point.Reach
public import Solution.HighColumns.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite backward heat operator, uniformly controlled at the intermediate cut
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
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}

def pullHeat (p : Data) (e : ℝ) (m : ℕ) (t : ℝ) (v : X) :=
  ∑ j ∈ Finset.range m, (Real.exp (e*μ p j*(t-past p e))*v j) • axis j

theorem pullHeat_apply (p : Data) (e : ℝ) (m : ℕ) (t : ℝ) (v : X) (j : ℕ) :
    pullHeat p e m t v j =
      if j < m then Real.exp (e*μ p j*(t-past p e))*v j else 0 := by
  change coeffCL j (∑ k ∈ Finset.range m, (Real.exp (e*μ p k*(t-past p e))*v k) • axis k) = _
  rw [map_sum]
  have hi (k : ℕ) : coeffCL j (axis k) = if j = k then 1 else 0 := axis_apply k _
  simp [hi]

theorem pullHeat_cont (p : Data) (e : ℝ) (m : ℕ) :
    Continuous (Function.uncurry (pullHeat p e m)) := by
  change Continuous (fun y : ℝ × X => pullHeat p e m y.1 y.2)
  unfold pullHeat
  refine continuous_finsetSum _ fun j _ => ?_
  exact (Continuous.mul (by fun_prop) ((coeffCL j).continuous.comp continuous_snd)).smul
    continuous_const

theorem pullHeat_sub (p : Data) (e : ℝ) (m : ℕ) (t : ℝ) (v w : X) :
    pullHeat p e m t (v-w) = pullHeat p e m t v - pullHeat p e m t w := by
  apply eq_of_coords
  intro j
  simp only [lp.coeFn_sub,Pi.sub_apply,pullHeat_apply]
  split <;> ring

namespace MiddleCut
variable (h : MiddleCut p e m)
include h

theorem keeps_iff (j : ℕ) : keeps m j ↔ j < m := by
  have := h.index
  unfold keeps pde
  omega

theorem undo (he : 0 ≤ e) (ht : past p e ≤ t) (v : X) :
    pullHeat p e m t (fieldHeat (slowRate p e) (t-past p e) v) = P m v := by
  apply eq_of_coords
  intro j
  rw [pullHeat_apply,P_apply,h.keeps_iff,fieldHeat_apply (slowRate_nonneg p he) (sub_nonneg.mpr ht)]
  simp [slowRate,← mul_assoc,← Real.exp_add]

theorem norm (ht : past p e ≤ t) (v : X) :
    ‖pullHeat p e m t v‖ ≤ Real.exp (A₀*(t-past p e))*‖P m v‖ := by
  apply norm_le_of_coords_mul (Real.exp_pos _).le
  intro j
  rw [pullHeat_apply,P_apply,h.keeps_iff]
  split
  · rename_i hj
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (h.upper _ hj) (sub_nonneg.mpr ht))) (abs_nonneg _)
  · simp

end MiddleCut

end FoldManifolds
