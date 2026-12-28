module
public import Solution.SmallRoll.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The slow high band dominates every fixed decay and inverse weight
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


theorem bulkRate_floor (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) (he : 0 < e) :
    ((J p e-1:ℕ):ℝ)/4 ≤ bulkRate p e := by
  have hi : p.B/e+1 ≤ J p e := (Real.add_one_le_exp _).trans (J_lower p e)
  have ht : 1 ≤ e*((J p e:ℝ)-1) := hB.trans ((div_le_iff₀' he).mp (by linarith))
  have hz := Nat.one_le_cast (α := ℝ) |>.mpr (J_pos p e)
  rw [bulkRate,M_pi hπ,Nat.cast_pred (J_pos p e)]
  linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hz)]

theorem bulkRate_large (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) (d : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), d ≤ bulkRate p e := by
  filter_upwards [self_mem_nhdsWithin,(J_real_limit (zero_lt_one.trans_le hB)).eventually
    (eventually_ge_atTop (4*d+1))] with e he hj
  have hi := bulkRate_floor hπ hB he
  rw [Nat.cast_pred (J_pos p e)] at hi
  linarith

theorem bulkRate_weight (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (grain p e)⁻¹ ≤ Real.exp (bulkRate p e/2) := by
  filter_upwards [self_mem_nhdsWithin,Moderate.grain_inv hB (1/8) (by norm_num)] with e he hj
  exact (le_abs_self _).trans (hj.trans (Real.exp_le_exp.mpr (by
    linarith only [bulkRate_floor hπ hB (show 0 < e from he)])))

theorem grain_limit (hh : 0 < p.h) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) :
    Tendsto (grain p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun e => q p (J p e)) (𝓝[>] (0:ℝ)) atTop := by
    simp only [q,μ_pi p hπ]
    exact tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (J_real_limit (zero_lt_one.trans_le hB)))
  exact (tendsto_rpow_neg_atTop hh).comp hi

end FoldManifolds

