module
public import Solution.HeatMargin.Scalars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The propagated defect and the displacement of first hits
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {σ θ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}

variable {U₀ V₀' : ℝ} {l₀ : ℕ}
namespace MarginCosts
variable (h : MarginCosts p l b C M N δ e E₀ D₀ θ σ c r)
include h

theorem balance (h₀ : 0 ≤ D₁) (hd : D₁ ≤ expM p e (-θ-9*σ)) :
    sameCost p l b C M N e D₀*D₁ ≤ expM p e (-θ-8*σ) := by
  refine (mul_le_mul ((le_abs_self _).trans h.same) hd h₀ (expM_pos _ _ _).le).trans_eq ?_
  rw [expM_mul]
  congr 1
  ring

theorem cubic (h₀ : 0 ≤ D₁) (hd : D₁ ≤ expM p e (-θ-9*σ)) :
    sameCost p l b C M N e D₀*D₁ ≤ expM p e (-σ)^3 := by
  rw [expM_pow]
  exact (h.balance h₀ hd).trans (expM_mono _ _ (by push_cast; linarith [h.slack,h.age]))

theorem cool : cooling p e c ≤ expM p e (-σ)^3 := by
  rw [expM_pow,cooling,← neg_mul]
  exact expM_mono _ _ (by push_cast; linarith [h.decay])

theorem displacement (hr : 0 ≤ p.r) (h₀ : 0 ≤ D₁) (hd : D₁ ≤ expM p e (-θ-9*σ)) :
    lateDistance p l b C M N e D₀ c D₁ ≤ r*e*expM p e (-σ)^2 := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.cool hr)
    (show (0:ℝ) ≤ 4 by norm_num)) (h.cubic h₀ hd)).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h.shift (sq_nonneg _))

theorem compensated (h₀ : 0 ≤ D₁) (hd : D₁ ≤ expM p e (-θ-9*σ)) (ht : e*t ≤ θ+σ) :
    sameCost p l b C M N e D₀*D₁*thermalFactor p (forceLip p l b C) e t ≤ expM p e (-σ) := by
  refine (mul_le_mul (h.balance h₀ hd) (h.backward _ ht)
    (thermalFactor_pos _ _ _ _).le (expM_pos _ _ _).le).trans ?_
  rw [expM_mul]
  exact expM_mono _ _ (by linarith [h.slack])

end MarginCosts

end FoldManifolds

