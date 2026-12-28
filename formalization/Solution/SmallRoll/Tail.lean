module
public import Solution.SmallRoll.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative-order control from the forward part of the mixed rows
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


theorem back_weight (hπ : p.L = Real.pi) (he : 0 < e) (hj : ¬backRows p e j) :
    q p (J p e) ≤ 16*q p j := by
  have ht : FoldManifolds.M p e ≤ 4*μ p j := by
    apply le_of_mul_le_mul_left _ he
    unfold backRows slowRate bulkRate at hj
    linarith
  rw [M_pi hπ,μ_pi _ hπ] at ht
  rw [q,q,μ_pi _ hπ,μ_pi _ hπ]
  linarith only [ht,sq_nonneg ((J p e:ℝ)-2),sq_nonneg (j:ℝ)]

theorem back_tail (hh : 0 ≤ p.h) (hπ : p.L = Real.pi) (he : 0 < e) (v : X) :
    ‖selectRows (fun j => ¬backRows p e j) (lower p (-p.h) v)‖ ≤
      ((16:ℝ)^p.h*grain p e)*‖v‖ := by
  have hp := grain_pos p e
  apply norm_le_of_coords_mul (by positivity)
  intro j
  rw [selectRows_apply]
  split
  · rename_i hj
    rw [lower_coord p (by linarith),show (-p.h-p.h)/2 = -p.h by ring,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [grain,Real.rpow_neg (q_pos p j).le,Real.rpow_neg (q_pos p _).le,← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (q_pos _ _) _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos (q_pos _ _) _)]
    rw [mul_comm,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) (q_pos p j).le]
    exact Real.rpow_le_rpow (q_pos _ _).le (back_weight hπ he hj) hh
  · rw [abs_zero]
    positivity

end FoldManifolds
