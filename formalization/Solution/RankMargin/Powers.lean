module
public import Solution.RankMargin.Choice
public import Solution.LiftBounds.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separate powers for label recovery and comparison at a common label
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

theorem neg_power_of_log (hn : 0 < n)
    (hr : a*FoldManifolds.M p e ≤ c*Real.log (n:ℝ)) :
    (n:ℝ)^(-c) ≤ expM p e (-a) := by
  rw [Real.rpow_def_of_pos (by positivity),expM,Real.exp_le_exp]
  linarith

namespace RankSlack
variable (h : RankSlack p θ σ d e n)
include h

theorem start : J p e ≤ n :=
  (Nat.le_mul_of_pos_left _ (inputBlock_pos p)).trans h.block

theorem positive : 0 < n := (J_pos _ _).trans_le h.start

theorem power : 1/(n:ℝ)^d ≤ expM p e (-(θ+10*σ)) := by
  have hi := neg_power_of_log h.positive h.regular
  rwa [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_natCast,← one_div] at hi

theorem difference
    (hx : InputPair p l n K b C e E₀ c (-p.h) S u v₀ v₁) :
    ‖low p e v₀-low p e v₁‖ ≤ |labelPrice p l b C e E₀| * expM p e (-(θ+10*σ)) := by
  rcases h.labels with hh|hh
  · rw [hx.exact_labels hh h.start,sub_self,norm_zero]
    exact mul_nonneg (abs_nonneg _) (expM_pos _ _ _).le
  exact (hx.physical_labels h.block).trans (mul_le_mul (le_abs_self _)
    (neg_power_of_log h.positive hh) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _))

theorem defect (hx : InputPair p l n K b C e E₀ c (-p.h) S u
      (entranceAt n (S.m e n) u) (entranceAt pde (S.m e pde) u))
    (ha : 1+|labelPrice p l b C e E₀| ≤ expM p e σ) :
    inputDefect p S d e n u ≤ expM p e (-θ-9*σ) := by
  refine (add_le_add h.power (h.difference hx)).trans ?_
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_right ha (expM_pos _ _ _).le).trans_eq ?_
  rw [expM_mul]
  congr 1
  ring

end RankSlack

end FoldManifolds

