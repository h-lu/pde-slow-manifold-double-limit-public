module
public import Solution.CenterMap.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovery of the low initial modes from their stopped observation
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

namespace CenterChart
variable (g : CenterChart p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀)
include g

variable (hc : c ∈ coreBall p e R)
include hc

theorem terminal_heat :
    ‖(lastField p n e m₀ c).snd -
      fieldHeat (slowRate p e) (m₀.τ c-past p e) (ext c)‖ ≤ leakSize p e a * ‖c‖ := by
  have ht := ((g.slow hc).change (g.box.zero_branch n) g.box).approx g.box le_rfl le_rfl
    (i := p.h) ⟨by linarith [g.quad.hh],le_rfl⟩ (Ioo_subset_Icc_self (g.step hc))
  rw [sub_zero,(g.launched hc).initial_slow,lower_self,lower_self,norm_ext] at ht
  rw [g.end_value hc]
  exact ht.2

theorem recovered :
    ‖recalled p n m e m₀ c - P m (ext c)‖ ≤ bandFactor p e A₀ * leakSize p e a * R := by
  have ht := (g.step hc).1.le
  rw [recalled,g.duration_eq hc,← g.cut.undo g.box.he.1.le ht,← pullHeat_sub]
  refine (g.cut.norm ht _).trans ?_
  rw [mul_assoc (bandFactor _ _ _)]
  exact mul_le_mul (bandFactor_bound (by norm_num [A₀]) (g.step hc).2.le)
    ((norm_P_le _ _).trans ((g.terminal_heat hc).trans
      (mul_le_mul_of_nonneg_left hc.2 g.box.leak_nn))) (norm_nonneg _) (bandFactor_pos _ _ _).le

theorem variation_cut (v : X) (d : ℝ) :
    ‖pullHeat p e m (m₀.τ c) (v+d • lastLoad p n e a φ κ₀ m₀ c)‖ ≤
      Real.exp (A₀*(m₀.τ c-past p e))*(‖P m v‖+|d| *fieldLeak p a) := by
  refine (g.cut.norm (g.step hc).1.le _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [P_add,P_smul]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_P_le _ _).trans (g.force_bound hc)) (abs_nonneg _)

end CenterChart

end FoldManifolds

