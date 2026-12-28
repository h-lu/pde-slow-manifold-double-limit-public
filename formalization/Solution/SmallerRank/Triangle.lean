module
public import Solution.BandLimits.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two operators close to the same reference in the relative inverse norm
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

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}
variable {D₇ D₈ ε₀ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}

variable {i : Test} {S' : Family} {C₀ : ℝ}


theorem drel_scaled {F G : Inv} (h : drel F G ≤ η) :
    ‖F-G‖ ≤ η*max ‖F‖ ‖G‖ := by
  rcases (show 0 ≤ max ‖F‖ ‖G‖ by positivity).eq_or_lt with hz|hp
  · rw [← hz,mul_zero]
    linarith only [norm_sub_le F G,le_max_left ‖F‖ ‖G‖,le_max_right ‖F‖ ‖G‖,hz]
  exact (div_le_iff₀ hp).mp h

theorem drel_via {F G H : Inv} (hf : drel H F ≤ η) (hg : drel H G ≤ η) (hh : η ≤ 1/2) :
    drel F G ≤ 4*η := by
  have h₀ := (drel_bounds H F).1.trans hf
  have hc : ‖H‖ ≤ 2*‖F‖ := by
    rcases le_total ‖H‖ ‖F‖ with h|h
    · linarith [norm_nonneg F]
    have hi := drel_scaled hf
    rw [max_eq_left h] at hi
    linarith only [norm_le_norm_sub_add H F,hi,mul_le_mul_of_nonneg_right hh (norm_nonneg H)]
  have hx : ‖H‖ ≤ 2*max ‖F‖ ‖G‖ := hc.trans (mul_le_mul_of_nonneg_left
    (le_max_left _ _) zero_le_two)
  have h₁ := (drel_scaled hf).trans (mul_le_mul_of_nonneg_left
    (max_le hx (by linarith [le_max_left ‖F‖ ‖G‖,norm_nonneg F])) h₀)
  have h₂ := (drel_scaled hg).trans (mul_le_mul_of_nonneg_left
    (max_le hx (by linarith [le_max_right ‖F‖ ‖G‖,norm_nonneg G])) h₀)
  unfold drel
  rcases (show 0 ≤ max ‖F‖ ‖G‖ by positivity).eq_or_lt with hz|hp
  · rw [← hz,div_zero]
    positivity
  rw [div_le_iff₀ hp]
  rw [norm_sub_rev] at h₁
  linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub F H G]

theorem score_via (hp : score Q P i ≤ η) (hp' : score Q P' i ≤ η) (hh : η ≤ 1/2) :
    score P P' i ≤ 4*η := by
  cases i with
  | relative => exact drel_via hp hp' hh
  | gap =>
    have h₀ := (score_nonneg _ _ _).trans hp
    simp only [score] at hp hp' ⊢
    rw [norm_sub_rev] at hp
    linarith only [h₀,hp,hp',norm_sub_le_norm_sub_add_norm_sub (proj P) (proj Q) (proj P')]

end FoldManifolds
