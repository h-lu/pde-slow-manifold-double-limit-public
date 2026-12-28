module
public import Solution.RankMargin.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing the finite number of dyadic blocks uniformly along a joint limit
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

theorem Joint.above_block (h : Joint ε ν₀) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (ha : Above (ratio p ε ν₀) 0) :
    ∀ᶠ j in atTop, inputBlock p * J p (ε j) ≤ ν₀ j := by
  obtain ⟨δ,hδ,hd⟩ := ha
  have hi := ((J_div_M hπ (zero_lt_one.trans_le hB)).comp h.2.1).const_mul (inputBlock p:ℝ)
  rw [mul_zero] at hi
  filter_upwards [hd,hi.eventually (eventually_lt_nhds hδ)] with j hj hj'
  rw [zero_add] at hj
  by_contra! hn
  have hx := Real.log_le_log (show 0 < (ν₀ j:ℝ) by exact_mod_cast (h.1 j).2)
    (Nat.cast_le.mpr hn.le)
  have hy := (Real.log_le_sub_one_of_pos
    (show (0:ℝ) < ↑(inputBlock p * J p (ε j)) by
      exact_mod_cast Nat.mul_pos (inputBlock_pos p) (J_pos _ _))).trans (sub_le_self _ zero_le_one)
  have hz := hj.trans (div_le_div_of_nonneg_right (hx.trans hy) (μ_nonneg p _))
  rw [Nat.cast_mul,mul_div_assoc] at hz
  exact not_lt.mpr hz hj'

theorem rank_positive (hh : 1/2 < p.h) (hθ : 0 ≤ θ)
    (h : StrictRank p ε ν₀ θ ∨ (p.R.g = 0 ∧ Above (ratio p ε ν₀) 0)) :
    Above (ratio p ε ν₀) 0 := by
  rcases h with ⟨a,ha,h⟩|h
  · have ht : 0 < 2*p.h+2 := by linarith
    refine ⟨a/(2*p.h+2),div_pos ha ht,?_⟩
    filter_upwards [h] with j hj
    rw [zero_add]
    exact (div_le_iff₀' ht).mpr ((le_add_of_nonneg_left hθ).trans hj)
  exact h.2

end FoldManifolds
