module
public import Solution.CenterCost.Normal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimating the full clock and label components by one slow output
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

namespace Located
variable (g : Located p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c)
include g

variable (h : HeatBasis p n e E₀ φ κ₀ (m₀.τ c) c P₁)
include h

theorem control_head (v : D) :
    e * ‖P m (quadSlow p n e φ κ₀ c (low p e v.snd) (m₀.τ c))‖ ≤ 4*‖(P₁ v).snd‖ := by
  have hh := mul_le_mul_of_nonneg_left (g.cut_bound h v) g.box.he.1.le
  linarith only [hh,g.clock_bound h v,mul_le_of_le_one_left (norm_nonneg (P₁ v).snd) g.box.one]

theorem fast_mean (v : D) :
    aMean (P₁ v) = v.fst * aMean (stoppedSpeed p n e m₀ c) +
      quadFast p n e φ κ₀ c (low p e v.snd) (m₀.τ c) 0 := by
  rw [g.value h v,aMean,WithLp.add_fst,WithLp.smul_fst,WithLp.add_fst,WithLp.add_fst,pt_fst,
    add_zero,show (slowAxis _).fst = 0 from rfl,add_zero,lp.coeFn_add,Pi.add_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rfl

theorem mean_bound (v : D) :
    |aMean (P₁ v)| ≤ |v.fst| + |quadFast p n e φ κ₀ c (low p e v.snd) (m₀.τ c) 0| := by
  rw [g.fast_mean h]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul,abs_of_pos (g.transverse.trans_le (g.speed_lower g.site))]
  exact mul_le_of_le_one_right (abs_nonneg _) (g.fast_speed g.site)

end Located

end FoldManifolds

