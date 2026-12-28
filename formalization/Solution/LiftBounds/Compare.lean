module
public import Solution.LiftBounds.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of two starting differentials after matching physical observations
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

theorem compare_bases (h : AtRoot p l pde K b C M δ N e H A κ' g')
    (hg : EntranceData p n κ) (h₀ : MatchedLabels p n e u u')
    (hr : HighRank p (d*2) U) (hd : 1/(n:ℝ)^d ≤ p.r)
    (ha : a ∈ Ioc 0 (1/4)) (ht : t ∈ Ico 1 (last p e)) (hs : s ∈ Ico 1 (last p e))
    (hΔ : |s-t| ≤ a^2) (hz : rootRate p e (forceLip p l b C)*(2*a) ≤ 1)
    (hB : HeatBasis p n e E₀ A κ s u P) (hB' : HeatBasis p pde e E₀ A κ' t u' P')
    (hc : sameCost p l b C M N e (U e)*(1/(n:ℝ)^d+‖u-u'‖) ≤ a^3)
    (hm : (2+3*lateMove p l b C δ e)*a ≤ e^10)
    (hx : E₀*(sameCost p l b C M N e (U e)*(1/(n:ℝ)^d+‖u-u'‖) *
      thermalFactor p (forceLip p l b C) e t + moveCost (forceLip p l b C)*a) ≤ e^10) :
    Beside (20*e^9) P P' := by
  apply hB'.close
  · rw [hB.time,hB'.time,add_sub_add_right_eq_sub]
    exact (h.data.two_velocities hg h.entrance h₀ hr ha ht hs hΔ hc).trans hm
  intro v
  have hi := h.two_labels hg h₀ hr hd ⟨ha.1,by linarith [ha.2]⟩ ht hs hΔ hz (low_idem p e v)
  rw [hB.leaf,hB'.leaf,add_sub_add_right_eq_sub]
  refine (mul_le_mul_of_nonneg_left hi (zero_le_one.trans hB.price)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hx (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) (by positivity)

theorem Beside.chain (h : Beside η Q P) (h' : Beside η Q' P') (hh : Beside η P P')
    (hη : 0 ≤ η) (hs : η ≤ 1/2) : Beside (8*η) Q Q' := by
  intro x
  have h₁ : ‖P' x‖ ≤ 2*‖Q' x‖ := by
    have hi := norm_le_norm_sub_add (P' x) (Q' x)
    rw [norm_sub_rev] at hi
    linarith only [hi,h' x,mul_le_mul_of_nonneg_right hs (norm_nonneg (P' x))]
  have h₂ : ‖P x‖ ≤ 2*‖P' x‖ := by
    linarith only [norm_le_norm_sub_add (P x) (P' x),hh x,
      mul_le_mul_of_nonneg_right hs (norm_nonneg (P' x)),norm_nonneg (P' x)]
  have hi := norm_sub_le_norm_sub_add_norm_sub (P x) (P' x) (Q' x)
  rw [norm_sub_rev (P' x)] at hi
  linarith only [hi,norm_sub_le_norm_sub_add_norm_sub (Q x) (P x) (Q' x),
    h x,h' x,hh x,mul_le_mul_of_nonneg_left h₁ hη,mul_le_mul_of_nonneg_left h₂ hη]

end FoldManifolds

