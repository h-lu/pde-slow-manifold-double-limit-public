module
public import Solution.QuadSign.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A one-sided estimate of the cross force on the mean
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

namespace SurfaceTest
variable (g : SurfaceTest p d₀ n m K b C M δ N e a u R A φ κ₀ c v₀)
include g

theorem damp (ht : t ∈ Icc (past p e) u) :
    ‖roll p (-p.h) (1/100) (past p e)
      (crossLoad p n e (rootPath p n e φ κ₀ c) (quadSlow p n e φ κ₀ c v₀)) t‖ ≤ 3*R :=
  (g.cross_roll g.weak_order _ _ ht).trans
    ((mul_le_mul_of_nonneg_left (g.slow_damp ht) (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq (by ring))

theorem mean_force (ht : t ∈ Icc (past p e) u) :
    Real.exp (1/100*(t-past p e)) *
      crossLoad p n e (rootPath p n e φ κ₀ c) (quadSlow p n e φ κ₀ c v₀) t 0 ≤ 16*R^2 := by
  have hd := g.slow_damp ht
  rw [roll_norm g.weak_order.2] at hd
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (g.cross_mean v₀ ht))
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hd (by linarith [g.orbit.step.posR] :
    0 ≤ 8*R)).trans_eq (by ring)

theorem principal_norm (hy : Principal p n (past p e) u
    (fastFactor (rootPath p n e φ κ₀ c)) y) (ht : t ∈ Icc (past p e) u) :
    let x := quadFast p n e φ κ₀ c v₀
    ‖roll p (-p.h) (1/100) (past p e) (x-terminalRatio x y u • y) t‖ ≤ 618*R := by
  have hh := (g.fast_eq v₀).principal g.orbit.box hy g.weak_order
    (b := 1/100) ⟨le_rfl,by norm_num⟩ (by linarith [g.orbit.step.posR] : 0 ≤ 3*R)
    (fun _ hr => g.damp hr) ht
  rw [lower_Q g.weak_order.2] at hh
  have hi := (norm_Q_le _).trans (g.entry g.weak_order v₀)
  exact hh.trans (by linarith [g.direction.weak])

end SurfaceTest

end FoldManifolds

