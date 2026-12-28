module
public import Solution.BendSize.Terms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact signed contribution of the slow square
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


variable {W₃ W₄ W₅ W₆ : X} {χ Λ₀ : ℝ} {V₄ V₅ : Path}

theorem QuadCase.diagonal (h : QuadCase p) (n : ℕ) (x : E) :
    bendLoad p n x x 0 + 4*‖lower p 0 x.snd‖^2 ≤
      2*‖x.fst‖*‖lower p (-p.h) x.fst‖ := by
  simp only [bendLoad,fastSlope,fastProduct_smul h.hh h.length,lp.coeFn_sub,Pi.sub_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,fastProduct_mean,average_sq p h.hh h.length]
  have ht := (le_abs_self _).trans (mean_bound h.hh h.length x.fst x.fst)
  rw [average_sq p h.hh h.length] at ht
  linarith


namespace FastDirection
variable (g : FastDirection p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀)
include g

theorem main_term (ht : t ∈ Icc (past p e) u) :
    Real.exp (1/5*(t-past p e)) * (bendIdeal p n e φ κ₀ c v₀ v₀ t 0 +
      4*‖lower p 0 (quadSlow p n e φ κ₀ c v₀ t)‖^2) ≤
      2*(D₀*pulseSize p)*grain p e := by
  have hh : -p.h ≤ p.h := by linarith [g.quad.hh]
  have h₁ := g.small t ht
  rw [roll_norm le_rfl,lower_self] at h₁
  have h₂ := (roll_mono hh (by norm_num : (-1:ℝ)/100 ≤ 2/5) ht.1 _).trans
    (g.weak_fast (by linarith [g.quick]) ht)
  rw [roll_norm hh] at h₂
  have h₃ := rolled_cross h₁ h₂ (norm_nonneg _) (norm_nonneg _) (sub_nonneg.mpr ht.1)
  refine (mul_le_mul_of_nonneg_left (g.quad.diagonal n _) (Real.exp_pos _).le).trans ?_
  unfold quadFast at h₃
  linarith only [h₃]

end FastDirection

end FoldManifolds

